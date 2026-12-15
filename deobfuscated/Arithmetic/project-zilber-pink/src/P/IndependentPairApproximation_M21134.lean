module
public import P.InvariantPairApproximation_M30483
public import P.WeightedFiberComparison_M05796
public import P.PolynomialSumBound_M52273
public import P.WeightedFiberEstimateOfEntropy_M11483
public import P.ExistsUniformWeightPowerBound_M89921
public import P.UltrascaleWeightedFiberEstimate_M61665
public import P.IndependentShiftEstimate_M27890
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExistsIterateCloseToConstant_M47972
public import P.ModularEstimateOfDomination_M58996

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L}

private theorem extension_sqrt_mul_nonneg {G : ℝ} (exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D) (hsq : 1 ≤ √G) :
    0 ≤ w.extension_set_of_finset * (√G + 1) :=
  mul_nonneg (le_trans (by norm_num) (le_trans exists_normalized_moment_derivative w.card_domain_le_bound)) (by linarith)

private theorem extension_sqrt_mul_le {G : ℝ} (exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    w.extension_set_of_finset * (√G + 1) ≤ 3000 * w.extension_set_of_finset * G := by
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := le_trans (by norm_num) (le_trans exists_normalized_moment_derivative w.card_domain_le_bound)
  have hsG : √G ≤ G := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hb : √G + 1 ≤ 3000 * G := by linarith
  have := mul_le_mul_of_nonneg_left hb h_loc_15926
  linarith

private theorem le_scaled_extension_mul {G : ℝ} (exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    G ≤ 3000 * w.extension_set_of_finset * G := by
  have h_ne_85 : 1 ≤ w.extension_set_of_finset := le_trans exists_normalized_moment_derivative w.card_domain_le_bound
  nlinarith

theorem FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q a)
    (hc : w.extension_set_of_finset ≤ sc.T) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (infinite_place_bounds_1 : Δ → 𝓞 L)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * basis_coordinate_size (w.is_transcendence_basis_sum_elim β) (infinite_place_bounds_1 c) ≤ sc.τ * q / 4) :
    dist (J.Y (w.galois_translate β X (infinite_place_bounds_1 ∘ Z)) ⊞₂ witt_lift_matrix_condition w.W Z) (J.Y X ⊞₂ witt_lift_matrix_condition w.W Z) ≤ 50 * sc.e := by
  have hω : w.GeneratedFunctionAlgebra sc.ω := J.generated_algebra_of_ideal_bounds
  have hX' : siegel_uniformization_1 (w.galois_translate β X (infinite_place_bounds_1 ∘ Z)) :=
    (Indep.finite_polynomial_system_estimate hX hXZ fun c => Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim β) q (infinite_place_bounds_1 c))).1
  have hτ : 0 < sc.τ := sc.tau_pos
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.dist_le_of_rare_residue_error P (J.Y (w.galois_translate β X (infinite_place_bounds_1 ∘ Z))) ⊞₂ w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z))
        (w.dist_le_of_rare_residue_error P (J.Y X) ⊞₂ w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.hol_101 sc.e _ := J.names X hX
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.GermExpressionBound := hω hP
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    obtain ⟨E, h_loc_22855, h_subset_72, hE, hle_121⟩ := independent_shift_estimate w hX hXZ infinite_place_bounds_1 hκ hSp sc.n
    have parabolic_lie_automorphism_iff_real : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ tan_101]
      push_cast
      have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      have h_le_8416 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) h_mem_1963) exists_normalized_moment_derivative
      linarith only [h_mem_1963, J.hat, h_le_8416]
    have h_loc_13119 : w.prime_power_lift_condition_1 P sc.n sc.τ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o)) := ⟨h_loc_22855, by linarith⟩
    have h_loc_1873 : w.prime_power_lift_condition_1 P sc.n sc.τ (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o)))
        (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (w.galois_translate β X (infinite_place_bounds_1 ∘ Z) o)) := by
      refine ⟨(Indep.finite_polynomial_system_estimate h_loc_22855 h_subset_72 fun c => Equiv.addRight (w.pow_100 P sc.n (infinite_place_bounds_1 c))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ h_loc_1873
    have d₂ := h₂ _ h_loc_13119
    have hcone : w.exists_derivation_over_algebraic_extension.con_100 P sc.n a (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ⊞₂
        witt_lift_matrix_condition (w.A.res P) Z = w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) Z := by
      simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
      simp only [FlatUltrafilterModel.exists_derivation_over_algebraic_extension]
      rw [← (w.core P).map_valuation_matrix_of_loc int_109]
      erw [← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have := com_125.Cone.filtration_shift_eq (w.sys P h7) (fun c => w.pow_100 P sc.n (infinite_place_bounds_1 c)) J.concatenate_intervals
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_loc_22855 h_subset_72
      simpa only [one_smul] using this
    rw [w.residue_error_eq_restriction hSp int_109]
    calc dist (w.dist_le_of_rare_residue_error P (J.Y (w.galois_translate β X (infinite_place_bounds_1 ∘ Z))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) (w.dist_le_of_rare_residue_error P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
        ≤ dist (w.dist_le_of_rare_residue_error P (J.Y (w.galois_translate β X (infinite_place_bounds_1 ∘ Z))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) +
          dist (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            (w.dist_le_of_rare_residue_error P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_translate_scaled_sum _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power])
  have hF0 : (witt_lift_matrix_condition w.W Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.W.eventual_residue_invariants (eventual_residue_model_of_local int_109)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_loc_23294 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := weighted_fiber_estimate_of_entropy w int_109 hsq he he1 (by rw [h_loc_23294]; exact hH)
  rw [h_loc_23294] at hFa
  have key := w.ultrascale_weighted_fiber_estimate sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (extension_sqrt_mul_nonneg w exists_normalized_moment_derivative hsq) (extension_sqrt_mul_le w exists_normalized_moment_derivative hG) h_loc_22551
  linarith

theorem FlatUltrafilterModel.InvariantPairApproximation.joint_uniformization_modulus_bound {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q a)
    (hc : w.extension_set_of_finset ≤ sc.T) (J' : w.InvariantPairApproximation sc β q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {Y' : characteristic_locus → mem_of_coordinate_extension w.D q'} (hXY : siegel_uniformization_1 (exi_114 X Y')) (hq : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 4) :
    dist (J.Y (w.galois_translate β X (w.conjugate_integer_family β Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  have hω : w.GeneratedFunctionAlgebra sc.ω := J.generated_algebra_of_ideal_bounds
  obtain ⟨hX, hY, h_arg_29⟩ := uniform_pair_iff.1 hXY
  have hX' : siegel_uniformization_1 (w.galois_translate β X (w.conjugate_integer_family β Y')) :=
    (Indep.finite_polynomial_system_estimate hX h_arg_29 fun c => Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim β) q (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) c))).1
  have hτ : 0 < sc.τ := sc.tau_pos
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_ne_zero_449 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.dist_le_of_rare_residue_error P (J.Y (w.galois_translate β X (w.conjugate_integer_family β Y'))) ⊞₂ w.dist_le_of_rare_residue_error P (J'.Y Y'))
        (w.dist_le_of_rare_residue_error P (J.Y X) ⊞₂ w.dist_le_of_rare_residue_error P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.hol_101 sc.e _ := J.names X hX
    have n₃ : sc.ω.hol_101 sc.e _ := J'.names Y' hY
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hSp : P ∈ w.GermExpressionBound := hω hP
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
    have h_le_8416 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      le_mul_of_one_le_left (le_trans (by positivity) h_mem_1963) exists_normalized_moment_derivative
    obtain ⟨E, h_arg_9144, h_loc_108, hE, h_loc_17103, hsum⟩ := uniformization_nonzero_frame w (β := β) hXY hSp sc.n
    obtain ⟨h_loc_22855, h_arg_7935, h_loc_24041⟩ := uniform_pair_iff.1 h_loc_108
    have parabolic_lie_automorphism_iff_real : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ tan_101]; push_cast; linarith only [h_mem_1963, J.hat, h_le_8416]
    have h_loc_2278 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_ne_zero_449]; push_cast; linarith only [h_mem_1963, J'.hat, h_le_8416]
    have hlo_172 : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 4 := by rw [div_le_iff₀ tan_101]; linarith
    have d₁ := h₁ (fun o => E o + h_arg_9144 o)
      ⟨(Indep.finite_polynomial_system_estimate h_arg_7935 h_loc_24041.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨h_loc_22855, by linarith⟩
    have d₃ := h₃ h_arg_9144 ⟨h_arg_7935, by linarith⟩
    have hcone : w.exists_derivation_over_algebraic_extension.con_100 P sc.n a (fun o => E o + h_arg_9144 o) ⊞₂ w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' h_arg_9144 =
        w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E ⊞₂ w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' h_arg_9144 := by
      simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
      simp only [FlatUltrafilterModel.exists_derivation_over_algebraic_extension]
      erw [← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have := com_125.Cone.filtration_sum_of_shift_le (w.sys P h7) J.concatenate_intervals J'.concatenate_intervals 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_loc_108
      simpa using this
    calc dist (w.dist_le_of_rare_residue_error P (J.Y (w.galois_translate β X (w.conjugate_integer_family β Y'))) ⊞₂ w.dist_le_of_rare_residue_error P (J'.Y Y'))
          (w.dist_le_of_rare_residue_error P (J.Y X) ⊞₂ w.dist_le_of_rare_residue_error P (J'.Y Y'))
        ≤ dist (w.dist_le_of_rare_residue_error P (J.Y (w.galois_translate β X (w.conjugate_integer_family β Y'))) ⊞₂ w.dist_le_of_rare_residue_error P (J'.Y Y'))
            (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a (fun o => E o + h_arg_9144 o) ⊞₂ w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' h_arg_9144) +
          dist (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a (fun o => E o + h_arg_9144 o) ⊞₂ w.exists_derivation_over_algebraic_extension.con_100 P sc.n a' h_arg_9144)
            (w.dist_le_of_rare_residue_error P (J.Y X) ⊞₂ w.dist_le_of_rare_residue_error P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (dist_translate_scaled_sum _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
          exact add_le_add ((dist_comm _ _).trans_le d₂) ((dist_comm _ _).trans_le d₃)
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith [sc.hundred_le_thirtieth_power])]; linarith [sc.hundred_le_thirtieth_power])
  have h_loc_10555 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.ultrascale_weighted_fiber_estimate sc hω hc (J.approx _ hX') (J.approx X hX) (J'.preserved_under_nonneg_shift Y' hY).mul_volume_ball_le_lintegral_of_circle_average
    (J'.approx Y' hY) (by linarith) (by linarith) (by linarith) (le_scaled_extension_mul w exists_normalized_moment_derivative hG) h_loc_22551
  linarith

theorem FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation_1 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q a)
    (hc : w.extension_set_of_finset ≤ sc.T) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (infinite_place_bounds_1 : Δ → 𝓞 L) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * basis_coordinate_size (w.is_transcendence_basis_sum_elim β) (infinite_place_bounds_1 c) ≤ τ₀ * q) :
    dist (J.Y (w.galois_translate β X (infinite_place_bounds_1 ∘ Z)) ⊞₂ witt_lift_matrix_condition w.W Z) (J.Y X ⊞₂ witt_lift_matrix_condition w.W Z) ≤
      50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hω : w.GeneratedFunctionAlgebra sc.ω := J.generated_algebra_of_ideal_bounds
  have hX' : siegel_uniformization_1 (w.galois_translate β X (infinite_place_bounds_1 ∘ Z)) :=
    (Indep.finite_polynomial_system_estimate hX hXZ fun c => Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim β) q (infinite_place_bounds_1 c))).1
  have hτ : 0 < sc.τ := sc.tau_pos
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have he : 0 < sc.e := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := le_trans sc.linear_count_le_log_cube (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.tau_eq_1]
  have h_le_114 : 0 ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w J hX'
    have hn₂ := FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w J hX
    have hd : dist (J.Y (w.galois_translate β X (infinite_place_bounds_1 ∘ Z)) ⊞₂ witt_lift_matrix_condition w.W Z) (J.Y X ⊞₂ witt_lift_matrix_condition w.W Z) ≤ 4 * √sc.T := by
      refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
      erw [dist_self]; rw [add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change isi_100 _ + isi_100 _ ≤ _
      linarith
    have congruent_one_pow : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have h_loc_10850 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) congruent_one_pow
    have hs : √(sc.T / 4) ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [h_loc_10850, hε, hT])
    have h_le_1065 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_loc_23778 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have h_loc_22551 : sc.ω.hol_101 (1 / 2) fun P =>
      dist (w.dist_le_of_rare_residue_error P (J.Y (w.galois_translate β X (infinite_place_bounds_1 ∘ Z))) ⊞₂ w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z))
        (w.dist_le_of_rare_residue_error P (J.Y X) ⊞₂ w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W Z)) ≤
          2 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.hol_101 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.hol_101 sc.e _ := J.names X hX
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_count_le_log_cube (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.GermExpressionBound := hω hP
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
    obtain ⟨E, h_loc_22855, h_subset_72, hE, hle_121⟩ := independent_shift_estimate w hX hXZ infinite_place_bounds_1 hκ hSp sc.n
    obtain ⟨E'', h_loc_129⟩ := w.exists_prime_power_coordinate_pair hSp (n := sc.n) hX'
    have parabolic_lie_automorphism_iff_real : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ tan_101]; push_cast
      have h_mem_1963 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
      have h_le_8416 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) h_mem_1963) exists_normalized_moment_derivative
      linarith only [h_mem_1963, J.hat, h_le_8416]
    have h_ne_zero_910 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_ne_zero_910] at hle_121
    have h_loc_19829 : siegel_uniformization_1 (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) :=
      (Indep.finite_polynomial_system_estimate h_loc_22855 h_subset_72 fun c => Equiv.addRight (w.pow_100 P sc.n (infinite_place_bounds_1 c))).1
    have d₁ := h₁ E'' ⟨h_loc_129.1, by linarith [h_loc_129.2]⟩
    have d₂ := h₂ E ⟨h_loc_22855, by linarith⟩
    have hcone : w.exists_derivation_over_algebraic_extension.con_100 P sc.n a (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ⊞₂
        witt_lift_matrix_condition (w.A.res P) Z = w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) Z := by
      simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
      simp only [FlatUltrafilterModel.exists_derivation_over_algebraic_extension]
      rw [← (w.core P).map_valuation_matrix_of_loc int_109]
      erw [← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
      congr 1
      have := com_125.Cone.filtration_shift_eq (w.sys P h7) (fun c => w.pow_100 P sc.n (infinite_place_bounds_1 c)) J.concatenate_intervals
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_loc_22855 h_subset_72
      simpa only [one_smul] using this
    have hp : thi_100 (fun o => E'' o - (E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := ResidueSums.frame_weight_nonneg (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o)) ≠
        w.pow_100 P sc.n (w.conjugate_integer_family β (w.galois_translate β X (infinite_place_bounds_1 ∘ Z)) o))
      have : thi_100 (fun o => E'' o - (E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ≠ 0) ≤
          thi_100 (fun o => E'' o ≠ w.pow_100 P sc.n (w.conjugate_integer_family β (w.galois_translate β X (infinite_place_bounds_1 ∘ Z)) o)) +
            thi_100 (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o)) ≠ w.pow_100 P sc.n (w.conjugate_integer_family β (w.galois_translate β X (infinite_place_bounds_1 ∘ Z)) o)) :=
        ResidueSums.measure_le_add_of_cover (fun o h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_loc_129.2]
    have h_loc_11016 : thi_100 (fun o => E'' o ≠ w.pow_100 P sc.n (w.conjugate_integer_family β (w.galois_translate β X (infinite_place_bounds_1 ∘ Z)) o)) ≤
        (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q := h_loc_129.2
    have h_le_4430 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have h_le_110 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_loc_19448
      have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_bound_eq, mul_le_mul_of_nonneg_left h_le_110 form_nonneg_of_mem]
    have h_le_1153 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun o => E'' o - (E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o)))) ≤
        Real.binEntropy (thi_100 fun o => E'' o - (E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ≠ 0) +
          (thi_100 fun o => E'' o - (E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_le_bin_entropy_add_mul_log (ResidueSums.loc_map_two h_loc_129.1.1 h_loc_19829.1 (fun a b => a - b)) 0
    have hp0 := ResidueSums.frame_weight_nonneg (fun o => E'' o - (E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ≠ 0)
    have h_loc_10850 : Real.binEntropy (thi_100 fun o => E'' o - (E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_le_4430 h_le_1153 (by linarith)
    have orbit_height : dist (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E'')
        (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o)))) ≤
        4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [com_125.FlatUltrafilterModel.con_100, dif_pos h7]
      simp only [FlatUltrafilterModel.exists_derivation_over_algebraic_extension]
      erw [(w.core P).coordinate_map_isometry.dist_eq]
      refine le_trans (com_125.Cone.filtration_increment_dist_le (w.sys P h7) J.concatenate_intervals (ϱ := 1) (fun μ _ => J.le_one 0 μ)
        h_loc_129.1 h_loc_19829) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [w.residue_error_eq_restriction hSp int_109]
    calc dist (w.dist_le_of_rare_residue_error P (J.Y (w.galois_translate β X (infinite_place_bounds_1 ∘ Z))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) (w.dist_le_of_rare_residue_error P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
        ≤ dist (w.dist_le_of_rare_residue_error P (J.Y (w.galois_translate β X (infinite_place_bounds_1 ∘ Z))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E'' ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) +
          dist (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E'' ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) +
          dist (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a (fun o => E o + w.pow_100 P sc.n (infinite_place_bounds_1 (Z o))) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z)
            (w.dist_le_of_rare_residue_error P (J.Y X) ⊞₂ witt_lift_matrix_condition (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (dist_translate_scaled_sum _ _ _ _) ?_) (le_trans (dist_translate_scaled_sum _ _ _ _) ?_)) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · erw [dist_self]; exact add_le_add orbit_height le_rfl
          · rw [hcone]
            refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_thirtieth_power sc.cubic_splitting_bound
  have hF0 : (witt_lift_matrix_condition w.W Z).mul_volume_ball_le_lintegral_of_circle_average = 0 := (w.W.eventual_residue_invariants (eventual_residue_model_of_local int_109)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_loc_23294 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := weighted_fiber_estimate_of_entropy w int_109 hsq he he1 (by rw [h_loc_23294]; exact hH)
  rw [h_loc_23294] at hFa
  have key := w.ultrascale_weighted_fiber_estimate sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (extension_sqrt_mul_nonneg w exists_normalized_moment_derivative hsq) (extension_sqrt_mul_le w exists_normalized_moment_derivative hG) h_loc_22551
  linarith

end com_125.Field.Quantitative_1
