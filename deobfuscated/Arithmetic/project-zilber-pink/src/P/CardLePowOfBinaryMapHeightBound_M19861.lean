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

def complex_realization_condition (e x C C' : ℕ) : Prop := ∀ (V : Val) (DifferentialGeneratingSystem : Frame) (T h i₀ i₁ v₀ K n : ℕ),
  frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z →
    (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v →
    2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    finite_size_condition_1 DifferentialGeneratingSystem T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩
      W (2 ^ (2 * k)) k

private lemma sum_sq_window_le {a b c l : ℕ} (h : 1 ≤ l) :
    a + 2 * b * (l + 1) + c ≤ (a + 4 * b + c) * l := by
  nlinarith

private lemma logarithmic_index_bound {r l : ℕ} (h : 1 ≤ l) : l * (3 * r + 3 * (l + 1)) ≤ (3 * r + 6) * l ^ 2 := by
  nlinarith [Nat.mul_le_mul_left (r * l) h, Nat.mul_le_mul_left l h]

open FiniteFamily_1 in
theorem card_le_pow_of_binary_map_height_bound {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C)
    (h4 : x ≤ C) (h5 : 2 ≤ c₂) (H : weighted_norm_bound_descent x c c₂ C) (H' : WronskianValuationBounds x C C') : ∃ C'', complex_realization_condition e x C C'' := by
  have complex_of_rooted_direction_system : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  obtain ⟨r, μ, tendsto_inv_pow_at_top_zero, μ2, hX, hA⟩ :=
    exists_separable_polynomial_relation (32 * (2 * curve_point_bound_of_auxiliary_bounds C + 1)) (4 * curve_point_bound_of_auxiliary_bounds C + 2) (by omega) (by omega) (by omega) h2
  set A := 32 * (2 * curve_point_bound_of_auxiliary_bounds C + 1) * c ^ r with valuation_test_element
  set P := finite_configuration_bound_2 C μ * 4 * c₂ ^ r with h_loc_13041
  set g := 2 * x + (C' + 1) + 11
  set G := g + x ^ r * curve_point_bound_of_auxiliary_bounds C + 1 + 1 with hG
  set D1 := 8 * finite_configuration_bound_2 C μ * x ^ r * curve_point_bound_of_auxiliary_bounds C with hD1
  set γ := r * C + 1 + P + g with hγ
  set δ := (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * G ^ 3 * D1 with hδ
  set C'' := γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C with hC
  refine ⟨C'', ?_⟩
  intro V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi intermediate_valuation_condition_holds_2 hk h_loc_22265 hz homogeneous_pred hk₀ wed_100 hv' hv₀ hT'
  set l := Nat.log 2 T + 2 with hl
  set w := n * ((C' + 1) * (7 * T) ^ 5)
  set M := 2 ^ (2 * k) * (k + 1) with h_loc_14898
  rw [mul_assoc] at wed_100
  obtain ⟨hF, -, prime_measure_bound_condition_1, n0, coordinate_not_mem, K0, -⟩ := id E
  have exi_119 : 3 ≤ l := by have := Nat.log_pos (b := 2) (n := T) (by norm_num) (by omega); omega
  have hT : T ≤ 2 ^ l :=
    (Nat.lt_pow_succ_log_self (by norm_num) T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have lp : ∀ a ≤ C'', l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans homogeneous_pred
  have padic_value_prime_zpow : 0 < n + l ^ 2 := by omega
  have h_le_7483 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ padic_value_prime_zpow).trans hk₀
  have hb := pow_mul_le_two_pow_1 (x := x) (a := C' + 1) exi_119 hT coordinate_not_mem
  have hw1 : (C' + 1) * (7 * T) ^ 5 ≤ w := Nat.le_mul_of_pos_left _ n0
  have hP : P + g * l ≤ γ * (n + l ^ 2) := by
    have : l ≤ n + l ^ 2 := (Nat.le_self_pow (n := 2) (by norm_num) l).trans (Nat.le_add_left _ _)
    calc _ ≤ P * (n + l ^ 2) + g * (n + l ^ 2) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ padic_value_prime_zpow) (Nat.mul_le_mul_left _ this)
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hy : x ^ (l + 1) * w * (x ^ r * (curve_point_bound_of_auxiliary_bounds C * T)) ≤ 2 ^ ((g + x ^ r * curve_point_bound_of_auxiliary_bounds C + 1) * l) := by
    calc _ ≤ 2 ^ (g * l) * (2 ^ (x ^ r * curve_point_bound_of_auxiliary_bounds C * l) * 2 ^ l) := by
          rw [← mul_assoc (x ^ r)]
          exact Nat.mul_le_mul hb (Nat.mul_le_mul ((Nat.lt_pow_self (by norm_num)).le.trans
            (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (by omega)))) hT)
      _ = _ := by ring
  have h_le_4497 : finite_configuration_bound_2 C μ * (4 * (x ^ (l + 1) * w) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = P * (x ^ (l + 1) * w) := by rw [h_loc_13041]; ring
      _ ≤ 2 ^ P * 2 ^ (g * l) := Nat.mul_le_mul (Nat.lt_pow_self (by norm_num)).le hb
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos hP
  have residue_subgroup := hom_congruence_of_trace_nondegenerate (l := l + 1) (w₀ := w) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) H H' E (by omega) complex_of_rooted_direction_system h4 (by omega)
    tendsto_inv_pow_at_top_zero (by omega) hX (by omega) (Dvd.intro _ rfl)
    ((Nat.mul_le_mul_right _ (Nat.le_succ C')).trans hw1)
    (((by omega : T ≤ 7 * T).trans (Nat.le_self_pow (n := 5) (by norm_num) _)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hw1))
    (multiplier_le_cubic (by omega) hy)
    (by rw [mul_right_comm]; exact (Nat.mul_le_mul_right _ (by omega)).trans hk₀)
    ((Nat.le_add_right n _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    ((by omega : r * C + 1 ≤ γ).trans (Nat.le_mul_of_pos_right _ padic_value_prime_zpow)) h_le_4497
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← valuation_test_element, ← hG, ← hD1] at residue_subgroup
  generalize h_le_2598 : (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * (G ^ 3 * l ^ 3) * D1 = D at residue_subgroup
  have hA2 : 2 ≤ A := (by omega : 2 ≤ 32 * (2 * curve_point_bound_of_auxiliary_bounds C + 1)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
  have h_le_1990 : 4000 * (curve_point_bound_of_auxiliary_bounds C + 1) ≤ D := by
    rw [← h_le_2598, hD1]; unfold finite_configuration_bound_2
    have : 1 ≤ G ^ 3 * l ^ 3 := Nat.mul_pos (pow_pos (by omega) 3) (pow_pos (by omega) 3)
    have : 1 ≤ x ^ r := Nat.one_le_pow _ _ (by omega)
    calc 4000 * (curve_point_bound_of_auxiliary_bounds C + 1) ≤ 3 * 10 ^ 8 * 1 * (8 * 1 * 1 * curve_point_bound_of_auxiliary_bounds C) := by unfold curve_point_bound_of_auxiliary_bounds; omega
      _ ≤ _ := by gcongr <;> omega
  have h_loc_19869 : D ≤ lam := by
    rw [← h_le_2598]
    calc _ ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * (G ^ 3 * l ^ 3) * D1 := by
          gcongr; exact sum_sq_window_le (by omega)
      _ = δ * l ^ 4 := by rw [hδ]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]; exact lp _ (by omega)
  have hgr : A ^ (Nat.log μ k + 1) ≤ z ^ 2 := pow_log_succ_le_sq h0 hA h_loc_22265 (by omega) (by omega)
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam := by
    have := (Nat.log_anti_left (n := k) (by norm_num) μ2).trans (Nat.log_mono_right (b := 2) hk)
    calc _ ≤ l * (3 * r + 3 * (l + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (3 * r + 6) * l ^ 2 := logarithmic_index_bound (by omega)
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]; exact lp _ (by omega)
  have hM : 0 < M := by positivity
  have h_ne_zero_699 : 2 ^ (T / 2 + k₀) ≤ v / M := (Nat.le_div_iff_mul_le hM).2 (by
    calc _ = 2 ^ (T / 2 + 2 * k + k₀) * (k + 1) := by rw [h_loc_14898]; ring
      _ ≤ 2 ^ (T / 2 + 2 * k + k₀) * T ^ C'' := Nat.mul_le_mul_left _
          ((by rw [sq]; have := Nat.mul_le_mul_left T (by omega : 2 ≤ T); omega :
            k + 1 ≤ T ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ v := hv')
  have h_loc_15804 : compact_chart_density_gluing (v / M) k = v / M * M := by unfold compact_chart_density_gluing; rw [mul_assoc]
  have abv_100 := Nat.div_mul_le_self v M
  have h7 := Nat.lt_div_mul_add (a := v) hM
  have h_loc_9582 : M ≤ v / M * M := Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow.trans h_ne_zero_699)
  rw [← h_loc_15804] at abv_100 h7 h_loc_9582
  have h_loc_102 : 2 * ((C' + 1) * v₀) ≤ v := by
    rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ (by omega)).trans hv₀
  have h_loc_4242 := Nat.mul_le_mul (Nat.mul_le_mul hgr h_loc_19869) abv_100
  have weight_submonoid := finite_scale_estimate residue_subgroup hF (by omega) (by omega) (by omega) hA2 h_le_1990 (Nat.log μ k + 1) i (v / M) k hi
    (by omega) (Nat.lt_pow_succ_log_self (by omega) k) hk h_ne_zero_699 (by omega) (h_loc_4242.trans hT')
  have hK : K * _ ≤ z ^ 2 * lam * K * v := (Nat.mul_le_mul_left K h_loc_4242).trans_eq (by ring)
  exact finite_size_condition_1.mono weight_submonoid (by unfold FiniteCountingParameters.Le; exact ⟨hj, hK, Nat.mul_le_mul_right _ hK, le_rfl, h_loc_4242⟩)
    (flat_on_subinterval hF hi intermediate_valuation_condition_holds_2) ((Nat.le_div_iff_mul_le hM).2 wed_100) le_rfl
    (Nat.le_mul_of_pos_left _ (by unfold curve_point_bound_of_auxiliary_bounds; omega))

end
end Ari_102.PolynomialEliminationData
