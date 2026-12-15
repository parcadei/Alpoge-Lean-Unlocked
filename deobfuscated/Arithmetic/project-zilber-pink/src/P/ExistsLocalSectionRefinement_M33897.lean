module
public import P.TwoStageEncodingInduction_M77574
public import P.SixthPowerLeWindow_M44782
public import P.ProjectiveGeneratorsTrdegBound_M88508
import P.ReducedGramCoordinateBound_M77479
import P.DyadicCardinalityBound_M43272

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

def counting_parameters_1 (x C K v w : ℕ) : FiniteCountingParameters := ⟨3, C * K * v * eta_100 w, C * K * v * eta_100 w, 0, x * v⟩

def weighted_norm_bound_descent (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (DifferentialGeneratingSystem : Frame) (T h i₀ i₁ v₀ K n : ℕ), frame_parameter_condition V DifferentialGeneratingSystem x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : FiniteCountingParameters), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    weighted_norm_bound DifferentialGeneratingSystem T h (i + 3) p W' (c₂ * N) (τ + C) w → weighted_norm_bound DifferentialGeneratingSystem T h i (counting_parameters_1 x C K (W * N * w) w + p) W N τ (x * w)

private lemma add_rotate_right (a b c : ℕ) : a + (b + c) = a + c + b := by
  omega

theorem exi_100 (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ weighted_norm_bound_descent x c c₂ C := by
  obtain ⟨l, hl, valued_field_specialization_condition⟩ := SiegelGeneratorStep.dyadic_cardinality_bound
  obtain ⟨x, j, hxj, hx⟩ := SiegelGeneratorStep.exists_dyadic_polynomial_majorant e l
  obtain ⟨C₁, weighted_degree_sequence_condition⟩ := @transfer Val.aeval_zero_of_universal_vanishing (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, HI⟩ := @two_stage_encoding_induction Val.aeval_zero_of_universal_vanishing x C₁
  obtain ⟨C, integral_finset, finite_group_eq, matrix_geometry_identity⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + (C₂ + 1) ≤ C ∧
      400000 * (C₂ + 1 + 2) + (C₂ + 1) * (2 * (1000 * (x + 3) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have level_ne_one : 1 ≤ l ^ 2 * (j + 1) ^ 5 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have exc_100 : 1 ≤ l * (j + 1) * 2 ^ j := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨x, 64 * l ^ 2 * (j + 1) ^ 5, l * (j + 1) * 2 ^ j * 64, C,
    (by norm_num : 2 ≤ 64 * 1).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 64 level_ne_one), hx,
    (by norm_num : 2 ≤ 1 * 64).trans (Nat.mul_le_mul_right 64 exc_100),
    integral_finset.trans Nat.lt_two_pow_self.le, by omega, ?_⟩
  intro V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n RationalMatrixAlgebraConditions i W W' N k τ w p hi₀ hi₁ h_loc_15795 h_ne_zero_831 h_loc_13343 h_loc_16518 h_loc_7837 hW h_arg_10289 h_le_5949 hv₀ h_loc_17032 HP
  obtain ⟨h_finite_128, hΔ, h_loc_20097, form_nonneg_of_mem, h_le_4595, hK0, C₀, C₀', β, φ, h_loc_21966, h_mem_195, h1, h2, h3, hD⟩ := RationalMatrixAlgebraConditions
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (by rintro rfl; simp at h_le_5949; omega)
  have polynomial_compatibility_6 : W ≤ 2 ^ T := le_trans (calc W = 1 * (W * 1) := by ring
    _ ≤ C * (W * N) := by gcongr; omega) h_arg_10289
  have polynomial_relation_iff : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans polynomial_compatibility_6)
  have h_loc_18551 : C ≤ W := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)
  have hw1 : 1 ≤ w := by omega
  have hlg : 1 ≤ eta_100 w := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hws : w ≤ K * w * eta_100 w := calc w = 1 * w * 1 := by ring
    _ ≤ K * w * eta_100 w := by gcongr; omega
  have hQ : ∀ i', i₀ ≤ i' → i' < i₁ → ∀ x' ≤ x + 1, admissible_support_index DifferentialGeneratingSystem.D i' (monomial_parameters K (x + 1) C₀ C₀' β w) x' w (K * w * eta_100 w) :=
    fun i' a b x' hx' => h_loc_21966.2 V DifferentialGeneratingSystem.D i' w x' (h_mem_195 i' a b) hD h_loc_16518 h_loc_7837 hx'
  have hI := HI V DifferentialGeneratingSystem.D i _ w _
    (SiegelGeneratorStep.encoding_condition_mono (support_bound_of_admissible (hQ i hi₀ (by omega) x (by omega)) hws) (by gcongr; omega))
    fun x' hx' => weighted_degree_sequence_condition V DifferentialGeneratingSystem.D (i + 1) _ x' w _ hx' (support_transfer_of_admissible (hQ (i + 1) (by omega) (by omega) x' hx') hx' hws)
  have h_loc_23993 : (C₂ + 1) * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans h_loc_13343
  have h_loc_9582 : 8 * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans h_loc_13343
  have h_loc_8940 : τ + C₂ + 1 ≤ w := by
    have := Nat.le_mul_of_pos_left τ (show 0 < C by omega)
    rw [Nat.mul_succ] at h_loc_13343; omega
  have h_loc_18819 : C ≤ 2 ^ T * W * N := h_loc_18551.trans (calc W = 1 * W * 1 := by ring
    _ ≤ 2 ^ T * W * N := by gcongr; exact Nat.one_le_two_pow)
  have h_loc_8030 := SiegelGeneratorStep.encoding_cardinality_step (K := K) (β := β) (by omega) hw1 h_loc_18819
    (h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hv₀)) (by ring))) h2 h3
  have bilinear_operation_bound := SiegelGeneratorStep.weighted_complexity_le (U := C * K * (W * N * w) * eta_100 w) matrix_geometry_identity hw1 hws
    (SiegelGeneratorStep.reduced_gram_coordinate_bound (by omega) hW (by omega) h_le_5949) (by ring)
  intro Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ one_sub_commutes_ad h_mem_999 h_le_1872 h_loc_7200
  have H := SiegelGeneratorStep.exists_uniform_card_bound (E := C₂ + 1) (σ := 2 ^ T * W * N / (8 * (x + 2))) hI
    (h_finite_128.fg_adjoin_and_is_transcendence_basis hi₀ (by omega) hi₁) Q J PrimeAdicLiftingHypotheses one_sub_commutes_ad h_mem_999 h_loc_15795 h_le_1872 h_ne_zero_831 (by omega) (by omega) h_loc_23993
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega)).trans h_arg_10289))
    (SiegelGeneratorStep.polynomial_triple_condition_mono h_loc_8030 (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega))))
    (Nat.mul_div_le _ _) (hΔ.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hv₀) (by ring))) le_rfl
    fun J' _ hJ' => valued_field_specialization_condition (i := i + 3) (τ := τ + C₂) (p := p) Q J' one_sub_commutes_ad
      (hJ'.trans (Nat.mul_le_mul_right N hxj)) h_loc_15795 ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW) polynomial_compatibility_6
      (by omega) h_le_5949 h_loc_8940 (by omega) (by omega) h_loc_17032 HP
  refine SiegelGeneratorStep.box_cardinality_estimate (by simpa using h_loc_7200) (SiegelGeneratorStep.box_mono H (add_rotate_right 3 p.f670928 0) ?_ ?_
    (show 0 + (p.α + 0) ≤ 0 + p.α by omega) ?_)
  · exact (add_rotate_right _ _ _).trans_le (Nat.add_le_add_right bilinear_operation_bound.1 _)
  · exact (add_rotate_right _ _ _).trans_le (Nat.add_le_add_right bilinear_operation_bound.2 _)
  · exact le_of_eq (show W * (N * (x * w)) + (p.S + 0) = x * (W * N * w) + p.S by ring)

end
end Ari_102.PolynomialEliminationData
