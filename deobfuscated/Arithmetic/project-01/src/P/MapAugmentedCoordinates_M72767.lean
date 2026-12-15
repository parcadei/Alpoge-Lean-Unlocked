import P.PolynomialConditionOfVojta_M59151
import P.HomCongruenceOfTraceNondegenerate_M55066

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open Ari_102 MvPolynomial NumberField translated_modular_norm Module finsupp_integer_weight_compatibility.number_ring_condition

private theorem map_augmented_coordinates {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (augmented_coordinates_1 z U V l)) = augmented_coordinates_1 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem map_extend_polynomial_family {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (extend_polynomial_family ρ u m i)) = extend_polynomial_family (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [extend_polynomial_family, map_rename]
  · simp [extend_polynomial_family]

private theorem is_unit_of_prod_is_unit {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open finsupp_integer_weight_compatibility.number_ring_condition.ArithmeticValuations in
theorem log_complexity_step_bound :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    hom_congruence_of_trace_nondegenerate e₀ (degree_bound_of_function B k) F ≤ J →
    2 ≤ twice_degree_sq_mul_exp_log_discriminant F ∧ 0 < J ∧ hom_congruence_of_trace_nondegenerate e₀ (B (polynomial_complexity_step k)) F ≤ 2 * J ∧
    (B (polynomial_complexity_step k) : ℝ) * Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ≤ J ∧ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ≤ J / 4 := by
  intro F _ _ B k J hk blo_104
  obtain ⟨hb, hmono, -, hei_109, -⟩ := discriminant_and_growth_bounds e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (polynomial_complexity_step k) := Nat.cast_nonneg _
  have hq : (degree_bound_of_function B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (polynomial_complexity_step k) + 1) := by
    simp only [degree_bound_of_function, polynomial_complexity_step]
    push_cast
    ring
  have tangent_size_one_of_height_axioms : 100 * ((B (polynomial_complexity_step k) : ℝ) + 1) ≤ degree_bound_of_function B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (polynomial_complexity_step k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have rat_norm_inv_two_le_one : 100 * (k : ℝ) ≤ degree_bound_of_function B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_loc_9989 := hei_109 (degree_bound_of_function B k) 1 he
  rw [pow_one] at h_loc_9989
  have hab : 0 ≤ Real.log (finrank ℚ F) * log_discriminant F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + log_discriminant F ≤ (1 + Real.log (finrank ℚ F) + log_discriminant F) := by
    nlinarith
  have h_loc_17231 : (degree_bound_of_function B k : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) ≤ J := by
    linarith
  have h_loc_3991 : 100 * (1 + Real.log (finrank ℚ F) + log_discriminant F) ≤
      (degree_bound_of_function B k : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_loc_16021 : 0 < J := by linarith
  have hμ := number_field_constant_pos F
  have h_loc_5018 := log_constant_eq_discriminant F
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_le_2832 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + log_discriminant F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have coefficient_norm_4 : Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ≤ 9 * (1 + Real.log (finrank ℚ F) + log_discriminant F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, h_loc_16021, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (log_discriminant F) := Real.one_le_exp hb
    unfold twice_degree_sq_mul_exp_log_discriminant
    nlinarith
  · have hle : B (polynomial_complexity_step k) ≤ degree_bound_of_function B k := by
      have : (B (polynomial_complexity_step k) : ℝ) ≤ degree_bound_of_function B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (polynomial_complexity_step k) : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) ≤
        (degree_bound_of_function B k : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) ≤
        (degree_bound_of_function B k : ℝ) * (1 + Real.log (finrank ℚ F) + log_discriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem arithmetic_polynomial_degree_estimate (hE : integral_basis_linear_independence_condition) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : uniform_number_field_estimate (fun F _ _ ι κ _ _ => house_le_three_mul_embedding_norm_condition F ι κ) e₀ n (3 * a) B) :
    uniform_number_field_estimate (fun F _ _ ι κ _ _ => arithmetic_polynomial_bound_condition_1 F ι κ) e₀ n a (degree_bound_of_function B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak blo_104
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM h_loc_9014
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, h_loc_16021, h_le_2507, hB', h_le_3510, polynomial_continuity_10⟩ := log_complexity_step_bound he F B k J hk blo_104
  have h_mem_2091 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ log_residue_norm (z (u j)) ≤ log_residue_norm U ∧
      lie_hom_of_commutator U ≤ lie_hom_of_commutator (z (u j)) + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ∧ lie_hom_of_commutator V ≤ lie_hom_of_commutator (z (u j)) + Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F) ∧
      lie_hom_of_commutator m ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) ∧ log_residue_norm m ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) :=
    fun j => logarithmic_bound_of_exp_and_log (exponential_bound_of_ideal_bound hE) logarithmic_height_theorem F (z (u j)) (hu j j.2).2.1
  choose U V m h_arg_5561 using h_mem_2091
  have h_le_8571 : k ≤ polynomial_complexity_step k := by unfold polynomial_complexity_step; nlinarith
  have h_le_492 : 3 * k ≤ polynomial_complexity_step k := by unfold polynomial_complexity_step; nlinarith
  have h_le_1564 : Fintype.card (level_index_type ι s) ≤ 3 * a := by
    simp only [level_index_type, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_le_7361 : Fintype.card (level_index_1 κ s) ≤ 3 * a := by
    simp only [level_index_1, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (polynomial_complexity_step k) ≤ degree_bound_of_function B k := by
    unfold degree_bound_of_function polynomial_complexity_step
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have log_height_le_of_size_bound := arithmetic_polynomial_condition_for_tuples F ι s J z u τ U V h_loc_16021 polynomial_continuity_10 hz fun j => ⟨(h_arg_5561 j).2.2.2.2.1, (h_arg_5561 j).2.2.2.2.2.1⟩
  have exists_bounded_automorphy_factor_1 := polynomial_product_condition_holds F ι κ s k (degree_bound_of_function B k) (B (polynomial_complexity_step k)) J z ρ u U V m hk hQ h_loc_16021 hρ fun j =>
    ⟨(h_arg_5561 j).1, (mul_le_mul_of_nonneg_left (h_arg_5561 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_arg_9578⟩ := logarithmic_number_field_bound_2 F ι s k J z u g γ M U V m hk hs h_loc_16021 h_le_3510
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_loc_9014
    fun j => ⟨(h_arg_5561 j).2.1, (h_arg_5561 j).2.2.1, (h_arg_5561 j).2.2.2.1, (h_arg_5561 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_loc_5765⟩ := hB F (level_index_type ι s) (level_index_1 κ s) s (polynomial_complexity_step k) (2 * J) h_le_1564 h_le_7361
    (by omega) (by omega) h_le_2507 (augmented_coordinates_1 z U V) (extend_polynomial_family ρ u m) (sequence_windows u s) g (level_weight_1 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) log_height_le_of_size_bound exists_bounded_automorphy_factor_1 hst hM' h_arg_9578
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_le_8571 hkp, ?_⟩
  rw [map_augmented_coordinates, map_extend_polynomial_family] at h_loc_5765
  refine polynomial_criterion_of_prime_field polynomial_system_condition_holds_4 polynomial_dependence_condition_holds (polynomial_system_of_prime_field_conditions polynomial_dependence_condition_holds prime_field_polynomial_law) polynomial_ideal_product_estimate prime_field_polynomial_law prime_field_condition_holds
    polynomial_coefficient_condition_holds_4 p ι κ n s k (polynomial_complexity_step k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn h_le_492 ?_ (fun j hj => (hu j hj).1) h_loc_5765
  have height_bound_prod : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact is_unit_of_prod_is_unit _ height_bound_prod

end w_arith.AllDegreesForm_1.LieFactorIsomorphism
