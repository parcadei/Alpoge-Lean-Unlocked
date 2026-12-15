import P.RationalParameterEstimate_M45830
import P.HouseZero_M17239
import P.MapNormAdjoinRoot_M33800

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial Ari_102
open D (self_pairing_eq_one_of_not_isomorphic)
open translated_modular_norm (lie_hom_of_commutator)

section
variable {F : Type} [Field F] [NumberField F]

theorem derivative_resultant_height_estimate (hS : degree_and_coeff_height_bound) (hR : specialized_root_height_bound) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) {rational_matrix_algebra_extension_condition : (𝓞 F)[X][X]}
    (hG : ValuativeRankOneBounds a N rational_matrix_algebra_extension_condition) {Λ : ℝ} (hΛ : has_normalized_inverse_data rational_matrix_algebra_extension_condition Λ) (h_loc_5564 : (N : ℝ) ≤ Λ) (eva_108 : isi_100 (up rational_matrix_algebra_extension_condition) (derivative (up rational_matrix_algebra_extension_condition)) ≠ 0)
    {t : F} (ht : (isi_100 (up rational_matrix_algebra_extension_condition) (derivative (up rational_matrix_algebra_extension_condition))).eval t = 0) :
    AbcStatement_1.ht t ≤ 2 * ((a * N ^ 2 : ℕ) + 1) * (1 + exists_valuation_adapted_coordinates a N 1 ^ 4 * (1 + 2 * Λ)) := by
  have h0 : 0 ≤ Λ := (Nat.cast_nonneg N).trans h_loc_5564
  have is_unit_of_matrix_base_change : (isi_100 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition)).map (algebraMap (𝓞 F) F) = isi_100 (up rational_matrix_algebra_extension_condition) (derivative (up rational_matrix_algebra_extension_condition)) := by
    rw [derivative_map]
    exact D.map_norm_adjoin_root_1 (mapRingHom (algebraMap (𝓞 F) F)) hG.monic _
  have hc : ∀ i, (derivative rational_matrix_algebra_extension_condition).coeff i = rational_matrix_algebra_extension_condition.coeff (i + 1) * C ((i : 𝓞 F) + 1) := fun i => by
    rw [coeff_derivative]; simp
  have hb : has_normalized_inverse_data (derivative rational_matrix_algebra_extension_condition) (2 * Λ) := fun i j => by
    rw [hc, coeff_mul_C]
    by_cases hi : i < N
    · have h₁ := D.log_house_mul_le_add ((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff j) ((i : 𝓞 F) + 1)
      have h₂ := D.log_house_nat_succ_le (F := F) i
      have h₃ : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      have h₄ := hΛ (i + 1) j
      unfold lie_hom_of_commutator at h₄ ⊢
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (p := rational_matrix_algebra_extension_condition) (by rw [hG.deg]; omega)]
      simp [lie_hom_of_commutator, house, h0]
  obtain ⟨exists_weighted_homogeneous_monic_relation, log_height_le_of_size_bound⟩ := hS a N F rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) (2 * Λ) ha hN hG
    ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
    (fun i => by
      rw [hc]
      exact (natDegree_mul_C_le _ _).trans ((hG.wt _).trans (Nat.mul_le_mul_left _ (by omega))))
    (fun i j => (hΛ i j).trans (by linarith)) hb
  exact hR _ F _ t _ (fun h => eva_108 (by rw [← is_unit_of_matrix_base_change, h, Polynomial.map_zero])) exists_weighted_homogeneous_monic_relation log_height_le_of_size_bound (by rw [is_unit_of_matrix_base_change]; exact ht)

end

theorem valuation_coordinate_bounds {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (exists_normalized_moment_derivative : 1 ≤ d) :
    exists_valuation_adapted_coordinates a N 1 ≤ exists_valuation_adapted_coordinates a N d ∧ 0 ≤ exists_valuation_adapted_coordinates a N 1 ∧ (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ exists_valuation_adapted_coordinates a N d ^ 3 ∧
      2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ exists_valuation_adapted_coordinates a N d ∧ 120 * (d : ℝ) ≤ exists_valuation_adapted_coordinates a N d ∧ (N : ℝ) ≤ exists_valuation_adapted_coordinates a N d ∧
      (galois_double_theta_translate a N : ℝ) + 1 ≤ exists_valuation_adapted_coordinates a N d ^ 2 ∧ exists_valuation_adapted_coordinates a N d ≤ (self_pairing_eq_one_of_not_isomorphic (2 * a * N) N d : ℝ) ∧
      20 * ((max a d : ℕ) : ℝ) ≤ exists_valuation_adapted_coordinates a N d := by
  obtain ⟨-, k₂, -, k₄, hle_110, -, h_loc_11798, h_arg_6719⟩ := pairing_degree_bounds ha hN exists_normalized_moment_derivative
  have hBc : exists_valuation_adapted_coordinates a N d = ((30 * a * N ^ 2 * d : ℕ) : ℝ) := by unfold exists_valuation_adapted_coordinates; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hB1 : exists_valuation_adapted_coordinates a N 1 ≤ exists_valuation_adapted_coordinates a N d := by
    unfold exists_valuation_adapted_coordinates; rw [Nat.cast_one]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hB0 : 0 ≤ exists_valuation_adapted_coordinates a N 1 := by unfold exists_valuation_adapted_coordinates; positivity
  have weight_le : (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ exists_valuation_adapted_coordinates a N d ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    unfold exists_valuation_adapted_coordinates
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have h_le_952 : 2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ exists_valuation_adapted_coordinates a N d := by
    refine le_trans ?_ hB1
    unfold exists_valuation_adapted_coordinates
    push_cast
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have h_le_2249 : 120 * (d : ℝ) ≤ exists_valuation_adapted_coordinates a N d := by rw [hBc]; exact_mod_cast h_arg_6719
  have hBN : (N : ℝ) ≤ exists_valuation_adapted_coordinates a N d := by rw [hBc]; exact_mod_cast h_loc_11798
  have h_loc_12207 : (galois_double_theta_translate a N : ℝ) + 1 ≤ exists_valuation_adapted_coordinates a N d ^ 2 := by rw [hBc]; exact_mod_cast k₂
  have h_le_3745 : exists_valuation_adapted_coordinates a N d ≤ (self_pairing_eq_one_of_not_isomorphic (2 * a * N) N d : ℝ) := by rw [hBc]; exact_mod_cast k₄
  have h_loc_13275 : 20 * ((max a d : ℕ) : ℝ) ≤ exists_valuation_adapted_coordinates a N d := by rw [hBc]; exact_mod_cast hle_110
  exact ⟨hB1, hB0, weight_le, h_le_952, h_le_2249, hBN, h_loc_12207, h_le_3745, h_loc_13275⟩

end w_arith.IntegralPoints_1
