module

public import P.CurvePointBoundOfAuxiliaryBounds_M61071

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FiniteFamily_1

variable {V : Val} {DifferentialGeneratingSystem : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def compact_chart_density_gluing (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def IterateUpperBound (V : Val) (DifferentialGeneratingSystem : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ compact_chart_density_gluing W k → D * compact_chart_density_gluing W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ compact_chart_density_gluing W k ≤ compact_chart_density_gluing W' (k / μ) ∧ 2 * compact_chart_density_gluing W' (k / μ) ≤ A * compact_chart_density_gluing W k ∧
      ∀ p : FiniteCountingParameters, i + (p.f670928 + E) ≤ i₁ → finite_size_condition_1 DifferentialGeneratingSystem T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        finite_size_condition_1 DifferentialGeneratingSystem T h i (p + bilinear_operation_bound K E (D * compact_chart_density_gluing W k)) W (2 ^ (2 * k)) (b * k)

lemma coprime_log_growth_estimate {γ L k k' : ℕ} (h_ne_zero_397 : 0 < γ) (h_loc_19327 : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧ G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧
      4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧ G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 8 = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
  have h1 : L * 2 ^ k' ≤ 2 ^ (2 * k') / γ := by
    rw [Nat.le_div_iff_mul_le h_ne_zero_397, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2 ^ (2 * k')) γ
  have h3 := Nat.lt_mul_div_succ (2 ^ (2 * k')) h_ne_zero_397
  have constantZero_1 : 0 < 2 ^ (2 * k') / γ := lt_of_lt_of_le (by positivity) h1
  generalize 2 ^ (2 * k') / γ = B at *
  have h4 : 2 ^ (2 * k') ≤ 2 * (γ * B) := by nlinarith
  refine ⟨B, _, constantZero_1, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3)) h4
  rw [e, mul_left_comm] at this
  omega

def finite_configuration_bound_2 (C μ : ℕ) : ℕ := 2 * μ * curve_point_bound_of_auxiliary_bounds C + 1

lemma auxiliary_scale_bounds_1 {μ X k k' : ℕ} (mu_ne_zero : 0 < μ) (com_109 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * curve_point_bound_of_auxiliary_bounds C + 2) * μ ≤ X) : curve_point_bound_of_auxiliary_bounds C * k + 1 ≤ finite_configuration_bound_2 C μ * k' ∧ finite_configuration_bound_2 C μ * k' + curve_point_bound_of_auxiliary_bounds C * k + 1 ≤ X * k' ∧
      finite_configuration_bound_2 C μ * (k' + 1) ≤ 2 * (2 * curve_point_bound_of_auxiliary_bounds C + 1) * (k + 1) := by
  have a1 := Nat.mul_le_mul_left (curve_point_bound_of_auxiliary_bounds C) h2
  have a2 := Nat.mul_le_mul_left (curve_point_bound_of_auxiliary_bounds C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have le_one_sub_inv_mul : k' ≤ μ * k' := Nat.le_mul_of_pos_left _ mu_ne_zero
  have iterate_two_pow_le_ack : finite_configuration_bound_2 C μ * (k' + 1) ≤ finite_configuration_bound_2 C μ * (2 * k') := Nat.mul_le_mul_left _ (by omega)
  rw [finite_configuration_bound_2] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma hom_congruence_of_trace_nondegenerate (H : weighted_norm_bound_descent x c c₂ C) (H' : WronskianValuationBounds x C C') (E : frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (complex_of_rooted_direction_system : c ≤ x)
    (xC : x ≤ C) (h_arg_3446 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (tendsto_inv_pow_at_top_zero : 0 < r) (mu_ne_zero : 0 < μ)
    (hX : (4 * curve_point_bound_of_auxiliary_bounds C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀) (hw₀ : C' * (7 * T) ^ 5 ≤ w₀)
    (hT₀ : T ≤ w₀) (hΛ : eta_100 (x ^ l * w₀ * (x ^ r * (curve_point_bound_of_auxiliary_bounds C * T))) ≤ Λ) (hκ : κ * μ ≤ k₀) (h_le_1469 : n ≤ κ)
    (h_loc_17468 : r * C + 1 ≤ κ) (h_le_4497 : finite_configuration_bound_2 C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    IterateUpperBound V DifferentialGeneratingSystem T h i₀ i₁ K (curve_point_bound_of_auxiliary_bounds C) μ (3 * r) (32 * (2 * curve_point_bound_of_auxiliary_bounds C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * finite_configuration_bound_2 C μ * x ^ r * curve_point_bound_of_auxiliary_bounds C)) k₀ W₀ v₁ := by
  intro i W k hi hk h_mem_1543 hW wed_100 hD
  have prime_measure_bound_condition_1 : 10 ^ 8 ≤ T := E.2.2.1
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have x1 : 1 ≤ x := c1.trans complex_of_rooted_direction_system
  have h_loc_22879 : 1 ≤ Λ := (one_le_ratio_multiplier _).trans hΛ
  have h_le_320 : 60 ≤ curve_point_bound_of_auxiliary_bounds C := Nat.le_add_left _ _
  have h_le_7312 : κ ≤ k / μ := (Nat.le_div_iff_mul_le mu_ne_zero).2 (by omega)
  have shifted_commutator_sandwich_eq_zero := Nat.mul_div_le k μ
  have ad_inclusion_eq := Nat.lt_mul_div_succ k mu_ne_zero
  generalize k / μ = k' at *
  have com_109 : 0 < k' := by omega
  have mul_106 : k ≤ 2 * μ * k' := by linarith [Nat.mul_le_mul_left μ com_109]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : k' ≤ k := (Nat.le_mul_of_pos_left _ mu_ne_zero).trans shifted_commutator_sandwich_eq_zero
  obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119⟩ := auxiliary_scale_bounds_1 mu_ne_zero com_109 shifted_commutator_sandwich_eq_zero mul_106 hX
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩ := auxiliary_lie_span_bound (C := C) (r := r) E.2.2.2.1 (h_le_1469.trans h_le_7312) (h_loc_17468.trans h_le_7312)
  have h_loc_19327 : 0 < finite_configuration_bound_2 C μ := Nat.succ_pos _
  generalize finite_configuration_bound_2 C μ = L at *
  have h_lt_946 : 0 < w₀ := by omega
  have h_le_3548 : T ≤ x ^ l * w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩ : ∃ β, β = x ^ l * w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ h_le_4497 h_le_3548
  have h_ne_zero_720 : 0 < β := by omega
  obtain ⟨B, G, constantZero_1, period_function_space, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := coprime_log_growth_estimate (by positivity) h_loc_19327
    (h_le_4497.trans (Nat.pow_le_pow_right two_pos h_le_7312)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  obtain ⟨g, hg⟩ : ∃ g, g = c₂ ^ r * G * (2 * B) * β := ⟨_, rfl⟩
  rw [show G * (4 * β * c₂ ^ r * B) = 2 * g by rw [hg]; ring] at level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
  obtain ⟨b, hb⟩ : ∃ b, b = x ^ r * w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * L * x ^ r * curve_point_bound_of_auxiliary_bounds C * compact_chart_density_gluing W k := ⟨_, rfl⟩
  rw [mul_assoc (_ * Λ) _ (compact_chart_density_gluing W k), ← hR] at hD ⊢
  have exponent_table : w ≤ curve_point_bound_of_auxiliary_bounds C * k := le_trans (by omega) (Nat.mul_le_mul_left _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  have evr_100 : L * k' + curve_point_bound_of_auxiliary_bounds C * k + 1 ≤ b := exists_square_decomposition_of_quartic.trans (hb ▸ Nat.mul_le_mul_left _ invariant_period_coefficient)
  have blm_100 : w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have def_100 : b ≤ x ^ r * (curve_point_bound_of_auxiliary_bounds C * T) := by rw [hb]; gcongr; exact exponent_table.trans (by gcongr)
  have par_102 : b + 4 * k' + (2 * k + 3) ≤ 2 * b := by have := Nat.mul_le_mul_right k h_le_320; omega
  have exists_affine_fourth_power_repr : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k h_le_320; omega
  have maximal_valuation_difference : W * L * (2 * g) * b ≤ R :=
    calc W * L * (2 * g) * b ≤ W * L * (8 * 2 ^ (2 * k)) * (x ^ r * (curve_point_bound_of_auxiliary_bounds C * (k + 1))) := by
          rw [hb]; gcongr; exact exponent_table.trans (by gcongr; omega)
      _ = R := by rw [hR, compact_chart_density_gluing]; ring
  have has_prescribed_valuation_weights_1 : compact_chart_density_gluing W k ≤ W * L * (2 * g) * w :=
    calc compact_chart_density_gluing W k = W * 2 ^ (2 * k) * (k + 1) := rfl
      _ ≤ W * (2 * g) * (L * w) := by
          gcongr
          · omega
          · exact exists_affine_fourth_power_repr.trans (Nat.mul_le_mul_left _ invariant_period_coefficient)
      _ = _ := by ring
  have e0 : c ^ r * (W * L * G) * 2 ^ (2 * k') = c ^ r * (W * L) * (8 * 2 ^ (2 * k)) := by rw [← lift_compatibility_of_intertwining]; ring
  have has_prime_valuation_power_bound : c ^ r * (W * L * G) * 2 ^ (2 * k') * (curve_point_bound_of_auxiliary_bounds C * k') ≤ R :=
    calc _ ≤ x ^ r * (W * L) * (8 * 2 ^ (2 * k)) * (curve_point_bound_of_auxiliary_bounds C * (k + 1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, compact_chart_density_gluing]; ring
  have h_le_2698 : R ≤ Λ * R := Nat.le_mul_of_pos_left _ h_loc_22879
  have weighted_norm_bound_descent : W ≤ W * L := Nat.le_mul_of_pos_right _ h_loc_19327
  have h_le_138 : W ≤ W * L * G := weighted_norm_bound_descent.trans (Nat.le_mul_of_pos_right _ period_function_space)
  refine ⟨c ^ r * (W * L * G), h_le_138.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp PolarizedPeriodData => ?_⟩
  · calc compact_chart_density_gluing W k = 1 * W * (1 * 2 ^ (2 * k)) * (k + 1) := by rw [compact_chart_density_gluing]; ring
      _ ≤ c ^ r * W * (8 * 2 ^ (2 * k)) * (L * (k' + 1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact exists_affine_fourth_power_repr.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [compact_chart_density_gluing, e0]; ring
  · calc 2 * compact_chart_density_gluing (c ^ r * (W * L * G)) k' = 16 * c ^ r * (W * 2 ^ (2 * k)) * (L * (k' + 1)) := by rw [compact_chart_density_gluing, e0]; ring
      _ ≤ 16 * c ^ r * (W * 2 ^ (2 * k)) * (2 * (2 * curve_point_bound_of_auxiliary_bounds C + 1) * (k + 1)) := by gcongr
      _ = _ := by rw [compact_chart_density_gluing]; ring
  have lie_derivation_defects : (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * R =
      (r * C + 2) * Λ * R + 2 * C' * l * Λ * R + 3 * 10 ^ 8 * (Λ * R) := by ring
  have e1 : c₂ ^ r * (W * L * G) * (2 * (2 * B * β)) = W * L * (2 * g) := by rw [hg]; ring
  have e2 : W * L * (2 * (c₂ ^ r * G * (2 * B))) * (x ^ l * (w₀ * b)) = W * L * (2 * g) * b := by rw [hg, hβ]; ring
  have spe_100 : x ^ l * (w₀ * b) = β * b := by rw [hβ]; ring
  have finite_prime_condition_of_max_valuation_diff : c₂ ^ r * (2 * (2 * B * β)) = 4 * β * c₂ ^ r * B := by ring
  have determinant_bounds_of_local_subgroups : c₂ ^ r * G * (2 * B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ h_ne_zero_720
  have continuous_polynomial_of_lie_reduction : 2 * g ≤ 2 ^ (2 * k + 3) := by rw [pow_add]; omega
  have matrix_bound_of_auxiliary_estimates : 2 * (2 * B * β) ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (finite_prime_condition_of_max_valuation_diff ▸ g2)
  have v1 : (C' + 1) * v₀ ≤ W * L * (2 * g) * w := hv₁.trans (wed_100.trans has_prescribed_valuation_weights_1)
  have exi_122 : 0 < b := by omega
  have h_le_824 : eta_100 (β * b) ≤ Λ := (ratio_multiplier_mono (Nat.mul_le_mul_left _ def_100)).trans hΛ
  have v2 : v₀ ≤ (C' + 1) * v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3 : C' * v₀ ≤ (C' + 1) * v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1 : C * R ≤ (r * C + 2) * Λ * R :=
    calc C * R = (1 * C + 0) * 1 * R := by ring
      _ ≤ _ := by gcongr <;> omega
  have adjoint_translation_formula : C' * (2 * R) ≤ 2 * C' * l * Λ * R :=
    calc C' * (2 * R) = 2 * C' * 1 * 1 * R := by ring
      _ ≤ _ := by gcongr; omega
  have AdjointGeneratingTriple : β ≤ 2 * B * β := Nat.le_mul_of_pos_left _ (by omega)
  have AnalyticParametrization := counting_bound_of_dvd H E c1 complex_of_rooted_direction_system xC h_arg_3446 (U := W * L * G) (N := 2 * (2 * B * β)) (R := R) (Λ := Λ) tez_100 twm_100 analytic_tensor_entry h_le_6298 hi
    (by omega) (finite_prime_condition_of_max_valuation_diff ▸ g2) (hW₁.trans (hW.trans h_le_138)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact maximal_valuation_difference)
    has_prime_valuation_power_bound (by omega)
    (hb ▸ (ratio_multiplier_mono (Nat.le_mul_of_pos_left _ h_ne_zero_720)).trans h_le_824) PolarizedPeriodData
  have differential_growth_estimate := wronskian_counting_estimate H' E (i := i + (p.f670928 + 3 * r)) (W := W * L) (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ exi_122)) (hW₂.trans (hW.trans weighted_norm_bound_descent))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ blm_100))) (e2 ▸ maximal_valuation_difference) (by omega) (spe_100 ▸ h_le_824)
  rw [spe_100] at differential_growth_estimate
  rw [← hb, show c₂ ^ r * (W * L * G) = W * (L * (c₂ ^ r * G)) by ring] at AnalyticParametrization
  have monodromy_comparison_condition := finite_family_parameter_bound (N := 2 ^ (2 * k)) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (by positivity) h_ne_zero_720 constantZero_1
    (by have : 2 * (c₂ ^ r * G * B * β) = g := by rw [hg]; ring
        omega) l1 evr_100 (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)))
    (by omega)
    (calc _ ≤ 10 ^ 8 * (2 * L) * W * g * (2 * b) := by rw [← hg]; gcongr; omega
      _ = 2 * 10 ^ 8 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10 * L * W * g * (2 * b) := by rw [← hg]; gcongr
      _ = 10 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr) AnalyticParametrization differential_growth_estimate (flat_on_subinterval E.1 hi (by simp only [component_add, bilinear_operation_bound]; omega))
  refine finite_size_condition_1.mono monodromy_comparison_condition ?_ (flat_on_subinterval E.1 hi (by simp only [component_add, bilinear_operation_bound]; omega)) le_rfl le_rfl le_rfl
  have weierstrass_rational_function_3 : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  simp only [FiniteCountingParameters.Le, component_add, cm_add, lower_sum_add, alpha_add, upper_sum_add, bilinear_operation_bound, lie_derivation_defects, mul_add K, mul_left_comm K (3 * 10 ^ 8)]
  omega

end FiniteFamily_1
end
end Ari_102.PolynomialEliminationData
