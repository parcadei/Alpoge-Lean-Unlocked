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

private lemma add_rotate_right (a b c : ℕ) : a + (b + c) = a + c + b := by omega

theorem exi_100 (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ weighted_norm_bound_descent x c c₂ C := by
  obtain ⟨l, analytic_at_of_local_condition, reindex_coefficients⟩ := SiegelGeneratorStep.dyadic_cardinality_bound
  obtain ⟨x, j, hj, hx⟩ := SiegelGeneratorStep.exists_dyadic_polynomial_majorant e l
  obtain ⟨C₁, tr⟩ := @transfer Val.aeval_zero_of_universal_vanishing (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, ins⟩ := @two_stage_encoding_induction Val.aeval_zero_of_universal_vanishing x C₁
  obtain ⟨E, hE⟩ : ∃ E, C₂ + 1 = E := ⟨_, rfl⟩
  obtain ⟨C, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + E ≤ C ∧
      400000 * (E + 2) + E * (2 * (1000 * (x + 1 + 2) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1 : 0 < l ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < l * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, _, l * (j + 1) * 2 ^ j * 64, C, by rw [mul_assoc]; omega, hx, by omega, c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V DifferentialGeneratingSystem T h i₀ i₁ v₀ K n ⟨hF, hΔ, hT, -, -, hK, C₀, C₀', β, φ, ⟨-, hφ⟩, is_unit_of_invertible_change, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ i W W' N k τ w p
    i0 ist_101 hN hk hw nhds_within_eq_of_generation_bounds h_loc_18535 hW h_loc_14161 h_loc_15221 wed_100 hc pb Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 h_le_1872 h_loc_7200
  have h_loc_9028 : E ≤ C := by omega
  have h_loc_23993 : E * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ h_loc_9028).trans hw
  have tez_100 : τ + C₂ + 1 ≤ w := by
    rw [← hE, add_mul, mul_add] at h_loc_23993; omega
  have twm_100 : k + 6 ≤ w := le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have exists_symplectic_action_with_shift : 1 ≤ N := Nat.pos_of_ne_zero fun o => by rw [o] at h_loc_15221; omega
  have h_loc_18551 : C ≤ W := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have h_le_8599 : W ≤ 2 ^ T :=
    (Nat.le_mul_of_pos_right _ exists_symplectic_action_with_shift).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans h_loc_14161)
  have h_le_3236 : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans h_le_8599)
  have h_loc_18819 : C ≤ 2 ^ T * W * N :=
    h_loc_18551.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ exists_symplectic_action_with_shift))
  have hv' : v₀ * 2 ^ T ≤ 2 ^ T * W * N * w := (Nat.mul_le_mul_right _ wed_100).trans_eq (by ring)
  have ws : w ≤ K * w * eta_100 w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold eta_100; positivity))
  have exists_hermitian_quadratic_potential := fun i' x' a b c => hφ V DifferentialGeneratingSystem.D i' w x' (is_unit_of_invertible_change i' a b) finite_prime_condition_of_max_valuation_diff nhds_within_eq_of_generation_bounds h_loc_18535 c
  have HI := ins V DifferentialGeneratingSystem.D i _ w _ (SiegelGeneratorStep.encoding_condition_mono (support_bound_of_admissible (exists_hermitian_quadratic_potential i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V DifferentialGeneratingSystem.D (i + 1) _ x' w _ a (support_transfer_of_admissible (exists_hermitian_quadratic_potential (i + 1) x' (by omega) (by omega) a) a ws)
  have val_111 := SiegelGeneratorStep.encoding_cardinality_step (K := K) (by omega) (show 1 ≤ w by omega) h_loc_18819
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 spe_100
  have step := SiegelGeneratorStep.exists_uniform_card_bound HI (hF.fg_adjoin_and_is_transcendence_basis i0 (by omega) ist_101) Q J PrimeAdicLiftingHypotheses hQ blo_104 hN h_le_1872 hk (by omega) (by omega) h_loc_23993
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ h_loc_9028) h_loc_14161)
    (SiegelGeneratorStep.polynomial_triple_condition_mono val_111 (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ h_loc_9028)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => reindex_coefficients Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) h_le_8599 (by omega) h_loc_15221 tez_100 twm_100 (by omega) hc pb
  obtain ⟨evr_100, blm_100⟩ := SiegelGeneratorStep.weighted_complexity_le (U := C * K * (W * N * w) * eta_100 w) curve_point_vanishing_of_fiber_hypotheses (by omega) ws
    (SiegelGeneratorStep.reduced_gram_coordinate_bound (by omega) hW (by omega) h_loc_15221) (by ring)
  refine SiegelGeneratorStep.box_mono (SiegelGeneratorStep.box_cardinality_estimate (by simpa using h_loc_7200) step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (add_rotate_right ..)) (Nat.add_le_add_right evr_100 p.cm)
  · exact le_trans (le_of_eq (add_rotate_right ..)) (Nat.add_le_add_right blm_100 p.s)
  · exact le_of_eq (show W * (N * (x * w)) = x * (W * N * w) by ring)

end
end Ari_102.PolynomialEliminationData
