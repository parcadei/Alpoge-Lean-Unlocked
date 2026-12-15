module

public import P.WronskianValuationBounds_M57599
public import P.FiniteIndexHeightBound_M78704
import P.PolynomialParameterBoundOfPowLe_M98439

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def complex_realization_condition (e x C C' : ℕ) : Prop := ∀ (V : Val) (DifferentialGeneratingSystem : Frame) (T h i₀ i₁ v₀ K n : ℕ), frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z → (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v → 2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    finite_size_condition_1 DifferentialGeneratingSystem T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩ W (2 ^ (2 * k)) k

open FiniteFamily_1 in
theorem card_le_pow_of_binary_map_height_bound {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C)
    (h5 : 2 ≤ c₂) (H : weighted_norm_bound_descent x c c₂ C) (H' : WronskianValuationBounds x C C') : ∃ C'', complex_realization_condition e x C C'' := by
  have complex_of_rooted_direction_system : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  have h_le_320 : 60 ≤ curve_point_bound_of_auxiliary_bounds C := Nat.le_add_left _ _
  obtain ⟨r, μ, tendsto_inv_pow_at_top_zero, μ2, hX, hA⟩ := exists_separable_polynomial_relation (32 * (2 * curve_point_bound_of_auxiliary_bounds C + 1)) (4 * curve_point_bound_of_auxiliary_bounds C + 2) (by omega) (by omega)
    (h1.trans complex_of_rooted_direction_system) h2
  obtain ⟨A, eA⟩ : ∃ A, A = 32 * (2 * curve_point_bound_of_auxiliary_bounds C + 1) * c ^ r := ⟨_, rfl⟩
  obtain ⟨finite_family_bound_17, eβ⟩ : ∃ g, g = 2 * x + (C' + 1) + 11 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = r * C + 1 + (finite_configuration_bound_2 C μ * 4 * c₂ ^ r + finite_family_bound_17) := ⟨_, rfl⟩
  obtain ⟨D₁, h_arg_12595⟩ : ∃ D₁, D₁ = 8 * finite_configuration_bound_2 C μ * x ^ r * curve_point_bound_of_auxiliary_bounds C := ⟨_, rfl⟩
  obtain ⟨δ, h_loc_8447⟩ : ∃ δ, δ = (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * (finite_family_bound_17 + (x ^ r * curve_point_bound_of_auxiliary_bounds C + 1) + 1) ^ 3 * D₁ := ⟨_, rfl⟩
  obtain ⟨C'', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ : ∃ C'', γ * μ ≤ C'' ∧ A ≤ C'' ∧ δ + 4 ≤ C'' ∧ 3 * r + 6 + 2 ≤ C'' ∧
      2 * (C' + 1) ≤ C'' ∧ C ≤ C'' := ⟨γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C, by omega⟩
  refine ⟨C'', fun V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hi' hk hz h_loc_13822 homogeneous_pred hk₀ hv1 polynomial_span_condition_holds h_le_6051 h_le_755 => ?_⟩
  have prime_measure_bound_condition_1 : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have A2 : 2 ≤ A := eA ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨l, el⟩ : ∃ l, l = Nat.log 2 T + 2 := ⟨_, rfl⟩
  rw [← el] at homogeneous_pred hk₀
  have exi_119 : 3 ≤ l := by have := Nat.log_pos one_lt_two (show 2 ≤ T by omega); omega
  have hT : T ≤ 2 ^ l := (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have opposite_eigenvalues_mul_eq_one : ∀ a, a ≤ C'' → l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans homogeneous_pred
  have hβ := pow_mul_le_two_pow_1 (x := x) (a := C' + 1) exi_119 hT E.2.2.2.2.1
  rw [← eβ] at hβ
  have tez_100 : (C' + 1) * (7 * T) ^ 5 ≤ n * ((C' + 1) * (7 * T) ^ 5) := Nat.le_mul_of_pos_left _ n0
  have twm_100 : T ≤ (C' + 1) * (7 * T) ^ 5 :=
    (le_trans (by omega) (Nat.le_self_pow (by omega) (7 * T))).trans (Nat.le_mul_of_pos_left _ C'.succ_pos)
  have analytic_tensor_entry : n ∣ n * ((C' + 1) * (7 * T) ^ 5) := dvd_mul_right _ _
  generalize n * ((C' + 1) * (7 * T) ^ 5) = w₀ at *
  have hΛ : eta_100 (x ^ (l + 1) * w₀ * (x ^ r * (curve_point_bound_of_auxiliary_bounds C * T))) ≤ (finite_family_bound_17 + (x ^ r * curve_point_bound_of_auxiliary_bounds C + 1) + 1) ^ 3 * l ^ 3 := by
    refine multiplier_le_cubic (by omega) ?_
    rw [add_mul, add_one_mul, pow_add 2, pow_add 2, ← mul_assoc (x ^ r)]
    gcongr
    exact le_two_pow_mul (by omega) _
  have h_mem_1338 : n + l ^ 2 ≤ γ * (n + l ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
  have h_le_5430 : γ * l ≤ γ * (n + l ^ 2) := Nat.mul_le_mul_left _ (le_add_left (Nat.le_self_pow two_ne_zero l))
  have h_le_157 : γ ≤ γ * l := Nat.le_mul_of_pos_right _ (by omega)
  have h_le_6351 : finite_configuration_bound_2 C μ * (4 * (x ^ (l + 1) * w₀) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = finite_configuration_bound_2 C μ * 4 * c₂ ^ r * (x ^ (l + 1) * w₀) := by ring
      _ ≤ 2 ^ (finite_configuration_bound_2 C μ * 4 * c₂ ^ r * l) * 2 ^ (finite_family_bound_17 * l) := Nat.mul_le_mul (le_two_pow_mul (by omega) _) hβ
      _ ≤ 2 ^ (γ * l) := by rw [← pow_add, ← add_mul]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos h_le_5430
  have h_le_7484 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ (by omega)).trans hk₀
  have Lv := hom_congruence_of_trace_nondegenerate H H' E (by omega) complex_of_rooted_direction_system h4 (by omega) (l := l + 1) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) tendsto_inv_pow_at_top_zero (by omega) hX (by omega) analytic_tensor_entry (le_trans (by gcongr; omega) tez_100) (twm_100.trans tez_100) le_rfl
    (le_trans (by rw [mul_right_comm]; gcongr) hk₀) (by omega) (by omega) h_le_6351
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← eA, ← h_arg_12595] at Lv
  have h_loc_22879 := one_le_ratio_multiplier (x ^ (l + 1) * w₀ * (x ^ r * (curve_point_bound_of_auxiliary_bounds C * T)))
  generalize eta_100 (x ^ (l + 1) * w₀ * (x ^ r * (curve_point_bound_of_auxiliary_bounds C * T))) = Λ at *
  obtain ⟨D, lie_derivation_defects⟩ : ∃ D, D = (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * Λ * D₁ := ⟨_, rfl⟩
  rw [← lie_derivation_defects] at Lv
  have D1 : 4000 * (curve_point_bound_of_auxiliary_bounds C + 1) ≤ D :=
    calc 4000 * (curve_point_bound_of_auxiliary_bounds C + 1) ≤ (0 + 3 * 10 ^ 8) * 1 * (8 * 1 * 1 * curve_point_bound_of_auxiliary_bounds C) := by omega
      _ ≤ D := by
          rw [lie_derivation_defects, h_arg_12595]
          gcongr
          exacts [Nat.zero_le _, Nat.succ_pos _, Nat.one_le_pow _ _ (by omega)]
  have D2 : D ≤ lam :=
    calc D ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * ((finite_family_bound_17 + (x ^ r * curve_point_bound_of_auxiliary_bounds C + 1) + 1) ^ 3 * l ^ 3) * D₁ := by
          rw [lie_derivation_defects]
          gcongr
          have a1 : r * C + 2 + 3 * 10 ^ 8 ≤ (r * C + 2 + 3 * 10 ^ 8) * l := Nat.le_mul_of_pos_right _ (by omega)
          have a2 : C' * (l + 1) ≤ C' * (2 * l) := Nat.mul_le_mul_left _ (by omega)
          linarith
      _ = δ * l ^ 4 := by rw [h_loc_8447]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (pol_103 (by omega) δ)
      _ ≤ lam := by rw [← pow_add]; exact opposite_eigenvalues_mul_eq_one _ eva_104
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam :=
    calc _ ≤ l * ((3 * r + 6) * l) := by
          have a1 := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right hk)
          have a2 : r ≤ r * l := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) (by linarith)
      _ = (3 * r + 6) * l ^ 2 := by ring
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (pol_103 (by omega) _)
      _ ≤ lam := by rw [← pow_add]; exact opposite_eigenvalues_mul_eq_one _ definable_exists_finite_coefficient_data
  have hg := pow_log_succ_le_sq (μ := μ) h0 (eA ▸ hA) hz (by omega) (definable_formula_exists_arrays.trans h_loc_13822)
  have P0 : 0 < 2 ^ (2 * k) * (k + 1) := by positivity
  have singleton_height_bound_iff : W ≤ v / (2 ^ (2 * k) * (k + 1)) := (Nat.le_div_iff_mul_le P0).2 (mul_assoc W _ _ ▸ hv1)
  have polynomial_differentiation_condition_1 : 2 ^ (T / 2 + k₀) ≤ v / (2 ^ (2 * k) * (k + 1)) := by
    refine (Nat.le_div_iff_mul_le P0).2 (le_trans ?_ polynomial_span_condition_holds)
    rw [← mul_assoc, ← pow_add, add_right_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C'' by omega)))
    have := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
    rw [sq]; omega
  have is_adjoint_weight_basis := Nat.div_mul_le_self v (2 ^ (2 * k) * (k + 1))
  have polynomial_differential_condition_15 := Nat.lt_mul_div_succ v P0
  generalize v / (2 ^ (2 * k) * (k + 1)) = W' at *
  have PolynomialSpecialization_18 : 2 ^ (2 * k) * (k + 1) ≤ W' * (2 ^ (2 * k) * (k + 1)) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) polynomial_differentiation_condition_1)
  rw [mul_add_one, mul_comm _ W'] at polynomial_differential_condition_15
  rw [← mul_assoc W'] at is_adjoint_weight_basis polynomial_differential_condition_15 PolynomialSpecialization_18
  change compact_chart_density_gluing W' k ≤ v at is_adjoint_weight_basis
  have polynomial_differential_condition_11 : v ≤ 2 * compact_chart_density_gluing W' k := by rw [compact_chart_density_gluing]; omega
  have y : A ^ (Nat.log μ k + 1) * D * compact_chart_density_gluing W' k ≤ z ^ 2 * lam * v := by gcongr
  have intermediate_field_data_2 : K * (A ^ (Nat.log μ k + 1) * D * compact_chart_density_gluing W' k) ≤ z ^ 2 * lam * K * v :=
    (Nat.mul_le_mul_left K y).trans (le_of_eq (by ring))
  have B := finite_scale_estimate Lv E.1 E.2.2.2.2.2.1 (by omega) (by omega) A2 D1 (Nat.log μ k + 1) i W' k hi (by omega)
    (Nat.lt_pow_succ_log_self μ2 k) hk polynomial_differentiation_condition_1 (by have := Nat.mul_le_mul_right v₀ normal_level_polynomial_bound; linarith) (y.trans h_le_755)
  exact finite_size_condition_1.mono B ⟨hj, intermediate_field_data_2, Nat.mul_le_mul_right _ intermediate_field_data_2, le_rfl, y⟩ (flat_on_subinterval E.1 hi hi') singleton_height_bound_iff le_rfl
    (Nat.le_mul_of_pos_left _ (by omega))

end
end Ari_102.PolynomialEliminationData
