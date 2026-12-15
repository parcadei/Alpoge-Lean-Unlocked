module
public import P.ObservableOfFactorization_M54315
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.PrimeProjectionErrorBound_M83079
public import P.ProjectionActionEqZeroOfLoc_M30268

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

def residue_pair_1 {q : ℕ} (P Ω v : ℕ) (X : characteristic_locus → ZMod q) : characteristic_locus → ZMod P × ZMod v :=
  exi_114 (derivation_residue_set P (exists_uniform_adjoint_residual_bound X)) (change_modulus_1 Ω v X)

variable (w : FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem local_residue_distance_bound (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, characteristic_locus → ZMod (q α)}
    (hX : siegel_uniformization_1 fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) {valuation_weight_1 z : ℝ} (hs : ∀ α, (s α : ℝ) ≤ valuation_weight_1)
    (hz : ∀ α, Real.log (q α) ≤ z) :
    dist ((w.A.pl P).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) s)) ProjectiveKobayashiChain.o ^ 2 ≤
      valuation_weight_1 ^ 2 * Fintype.card σ * z := by
  have hI : joint_observable_condition fun α => residue_pair_1 P (Ω α) (v α) (X α) := residue_change_modulus (P : ℕ) hX
  have h_loc_20584 : ∀ α, siegel_uniformization_1 (X α) := (joint_iff_marginals_and_independence.1 hX).1
  rw [(w.A.pl P).dist_basepoint_eq_filtration_value, maximal_ideal_map_fixed (projection_component_eq_zero (A := w.A) hI.1 s), ← pairing_self_eq_norm_sq,
    bilinear_form_convex_lifts w.A.toNormalizedMeasureAction ⟨2, by norm_num, by norm_num⟩ hI hI.1]
  have hH : ∀ α, H (residue_pair_1 P (Ω α) (v α) (X α)) ≤ z := by
    intro α
    have h1 : H (residue_pair_1 P (Ω α) (v α) (X α)) ≤ H (X α) :=
      entropy_le_of_observable (h_loc_20584 α).1 (fun ω ω' h => by simp [residue_pair_1, exi_114, derivation_residue_set, exists_uniform_adjoint_residual_bound, change_modulus_1, h])
    have h2 : H (X α) ≤ Real.log (q α) := by
      have h3 := entropy_le_log_card_of_loc (h_loc_20584 α).1
      rwa [ZMod.card] at h3
    exact h1.trans (h2.trans (hz α))
  calc ∑ α, (s α : ℝ) * s α * H (residue_pair_1 P (Ω α) (v α) (X α)) ≤ ∑ _α : σ, valuation_weight_1 ^ 2 * z := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hs0 : (0 : ℝ) ≤ s α := (s α).2
        have h_ne_zero_173 := entropy_nonneg (residue_pair_1 P (Ω α) (v α) (X α))
        have hss : (s α : ℝ) * s α ≤ valuation_weight_1 ^ 2 := by nlinarith [hs α]
        calc (s α : ℝ) * s α * H (residue_pair_1 P (Ω α) (v α) (X α))
            ≤ valuation_weight_1 ^ 2 * H (residue_pair_1 P (Ω α) (v α) (X α)) := mul_le_mul_of_nonneg_right hss h_ne_zero_173
          _ ≤ valuation_weight_1 ^ 2 * z := mul_le_mul_of_nonneg_left (hH α) (sq_nonneg _)
    _ = valuation_weight_1 ^ 2 * Fintype.card σ * z := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem weighted_log_sum_le (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, characteristic_locus → ZMod (q α)}
    (hX : siegel_uniformization_1 fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) (r : ℝ≥0) :
    r * ∑ α, (s α : ℝ) * Real.log (v α) ≤
      (w.A.pl P).b (r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω))
        ((w.A.pl P).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) s)) := by
  have hI : joint_observable_condition fun α => residue_pair_1 P (Ω α) (v α) (X α) := residue_change_modulus (P : ℕ) hX
  have h_loc_20584 : ∀ α, siegel_uniformization_1 (X α) := (joint_iff_marginals_and_independence.1 hX).1
  have h_loc_23300 : joint_observable_condition fun α => change_modulus_1 (Ω α) (v α) (X α) :=
    characteristic_family_postcomp hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have h_le_6571 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun β => (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω β) (v β) (X β)) :=
    (first_iterate_eq_joint_value w.A.toNormalizedMeasureAction h_loc_23300 h_loc_23300.1).symm
  have h_loc_2284 : (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [← first_iterate_eq_joint_value w.A.toNormalizedMeasureAction h_loc_23300 h_loc_23300.1]
    exact projection_component_eq_zero h_loc_23300.1 1
  have hlo_102 : ∀ α, Real.log (v α) ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω))
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (residue_pair_1 P (Ω α) (v α) (X α))) := by
    intro α
    rw [h_le_6571, matrix_family_pairing_comm]
    refine le_trans ?_ (sum_bilinear_form_le _ Finset.univ _)
    rw [Finset.sum_eq_single α]
    · rw [one_smul, pairing_eq_entropy_of_observable (Z' := change_modulus_1 (Ω α) (v α) (X α)) (hI.1 α) (fun ω ω' h => congrArg Prod.snd h),
        entropy_uniform (siegel_uniformization_change_modulus (hq α) (h_loc_20584 α)), ZMod.card]
    · intro β _ hβ
      rw [one_smul, matrix_family_pairing_comm]
      exact valuation_matrix_comp_2 w.A.toNormalizedMeasureAction hI hβ Prod.snd
    · intro h
      exact absurd (Finset.mem_univ α) h
  have hb := (w.A.pl P).bound_smul r 0 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)
    ((w.A.pl P).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) s))
  rw [Mri_100.scalar_action_zero] at hb
  rw [hb]
  refine mul_le_mul_of_nonneg_left ?_ r.2
  have admissible_forms_criterion := ((w.A.pl P).pairing_le_and_dist_sq_le (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)
    (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) s)).1
  rw [maximal_ideal_map_fixed h_loc_2284, maximal_ideal_map_fixed (projection_component_eq_zero (A := w.A) hI.1 s)] at admissible_forms_criterion
  refine le_trans ?_ admissible_forms_criterion
  unfold exists_iterate_close_to_constant
  refine le_trans ?_ (sum_bilinear_form_le _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  rw [matrix_family_bilinear_form_smul_right]
  exact mul_le_mul_of_nonneg_left (hlo_102 α) (s α).2

theorem scaled_residue_pairing_bound {X : ∀ α, characteristic_locus → ZMod (q α)} (P : Nat.Primes) (s t : σ → ℝ≥0) (valuation_weight_1 : ℝ≥0)
    (hst : s = valuation_weight_1 • t) (y : w.A.M.F) {K : ℝ}
    (hK : matrix_family_bilinear_form (w.A.map_105 P y).exists_maximal_ideal_of_valuation (w.A.map_105 P (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) t)).exists_maximal_ideal_of_valuation
      ≤ K) :
    (w.A.pl P).b y ((w.A.pl P).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) s)) ≤
      valuation_weight_1 * K + 2 * isi_100 y.exists_maximal_ideal_of_valuation := by
  have hs : exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) s =
      valuation_weight_1 • exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) t := by
    rw [hst, close_to_constant_smul]
  rw [hs]
  calc _ ≤ valuation_weight_1 * matrix_family_bilinear_form (w.A.map_105 P y).exists_maximal_ideal_of_valuation
          (w.A.map_105 P (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) t)).exists_maximal_ideal_of_valuation + 2 * isi_100 y.exists_maximal_ideal_of_valuation :=
        prime_projection_error_bound (dense_place_measure w.A) P y _ valuation_weight_1
    _ ≤ valuation_weight_1 * K + 2 * isi_100 y.exists_maximal_ideal_of_valuation := by gcongr

theorem centered_equivariant_residue_bound (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, siegel_uniformization_1 X → (S α X).mul_volume_ball_le_lintegral_of_circle_average = 0) {X : ∀ α, characteristic_locus → ZMod (q α)} (hX : siegel_uniformization_1 fun ω α => X α ω)
    (P : Nat.Primes) (s t : σ → ℝ≥0) (valuation_weight_1 : ℝ≥0) (hst : s = valuation_weight_1 • t) (ht : ∀ α, t α ≤ 1) (r : ℕ) (hr : 1 ≤ r)
    {T τ σ₀ κ₁ κ₂ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_loc_17262 : τ ≤ 1 / 4) (hnorm : ∀ α, isi_100 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : characteristic_locus → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (valuation_of_directional_difference (X α) (κ ∘ Z)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (S α (X α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : characteristic_locus → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z))
    (h_loc_8795 : ∀ α, matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) ≤ κ₂) :
    (w.A.pl P).b (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω))
        ((w.A.pl P).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) s)) ≤
      ∑ α, (s α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        valuation_weight_1 * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * exists_uniform_approximation_exponent (2 * τ) T))) +
        2 * isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)).exists_maximal_ideal_of_valuation := by
  have h_loc_20584 : ∀ α, siegel_uniformization_1 (X α) := (joint_iff_marginals_and_independence.1 hX).1
  have hI : joint_observable_condition fun α => residue_pair_1 P (Ω α) (v α) (X α) := residue_change_modulus (P : ℕ) hX
  have h_loc_23300 : joint_observable_condition fun α => change_modulus_1 (Ω α) (v α) (X α) :=
    characteristic_family_postcomp hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have hcap := factored_modulus_estimate w hq S hS hS0 hX P t ht (2 * r) (by omega) hT hτ h_loc_17262 hnorm hshift hpos h_loc_8795
  have hy0 : (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [Mri_100.filtration_sum_projection, com_125.projection_weighted_sum_eq_zero, Mri_100.residue_weight_eq_succ, ← first_iterate_eq_joint_value w.A.toNormalizedMeasureAction h_loc_23300 h_loc_23300.1,
      projection_component_eq_zero h_loc_23300.1 1, Finset.sum_eq_zero fun α _ => hS0 α (X α) (h_loc_20584 α)]
    simp
  have hK := scaled_residue_pairing_bound w (X := X) P s t valuation_weight_1 hst
    (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω))
    (K := ∑ α, (t α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * exists_uniform_approximation_exponent (2 * τ) T))) (by
      rw [← Ari_102.PrimeLocalAnalysis.Lift.map_residue_centered, ← Ari_102.PrimeLocalAnalysis.Lift.map_residue_centered, maximal_ideal_map_fixed hy0, maximal_ideal_map_fixed (projection_component_eq_zero (A := w.A) hI.1 t),
        restriction_commutes_with_iteration w P hI hI.1 t]
      exact hcap)
  refine hK.trans (le_of_eq ?_)
  have hs' : ∀ α, (s α : ℝ) = valuation_weight_1 * t α := fun α => by rw [hst]; simp [Pi.smul_apply, smul_eq_mul]
  simp only [hs']
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

end com_125
