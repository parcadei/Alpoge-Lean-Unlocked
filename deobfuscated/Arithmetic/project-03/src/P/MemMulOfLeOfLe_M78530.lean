module
public import P.RealBoundOfPrimeEstimates_M25128
public import P.MulMono_M45959
public import P.WeightSingle_M81211
import P.BoxParametrizationBot_M08473

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem associated_submodule_mono_of_le {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (h : k ≤ k') : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r := by
  unfold associated_submodule_2
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans ?_)
  exact_mod_cast h

private theorem weight_filtration_mono {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem mem_mul_of_le_of_le {A : Type} [CommSemiring A] {R : Type} [Semiring R] [Algebra A R]
    {M M' N N' : Submodule A R} (hM : M ≤ M') (hN : N ≤ N') {x : R} (hx : x ∈ M * N) : x ∈ M' * N' :=
  have h : M * N ≤ M' * N' := mul_le_mul' hM hN
  h hx

private theorem weighted_specialization_bound (hMin : prime_pow_dvd_eval_one_zero_condition) (h_loc_667 : polynomial_conversion_condition) (h_loc_22189 : iterate_weight_inequality_condition) (h_loc_18205 : polynomial_relation_property)
    {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hF : F.IsHomogeneous d) (hr : 2 ≤ r) (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : exists_partial_specialization_lift F x y ≠ 0) (ha₀ : exists_partial_specialization_lift F 1 0 ≠ 0) (j : level_polynomial_index (r ^ 2 + 1)) :
    eval (bivariate_coefficient_vector r F x y) (level_polynomial F (r ^ 2 + 1) j) = 0 := by
  rcases j with j | j
  · fin_cases j
    · show eval (bivariate_coefficient_vector r F x y) (X (Sum.inl 2) - rename (binary_variable_index (r ^ 2 + 1)) F) = 0
      rw [map_sub, eval_X, eval_rename]
      have hz : bivariate_coefficient_vector r F x y ∘ binary_variable_index (r ^ 2 + 1) = ![x, y] := by
        funext i
        fin_cases i <;> rfl
      rw [hz]
      exact sub_self (exists_partial_specialization_lift F x y)
    · show eval (bivariate_coefficient_vector r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      rw [map_sub, map_mul, eval_X, eval_X, eval_X]
      have hs := (h_loc_667 (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) ha₀ hy.ne' hm
        fun l k hl h1 h2 => hMin d F x y l k hF hxy hl h1 h2).1
      show y - (distinguished_relation_term (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) * (integer_parameter_bound (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) = 0
      rw [← Nat.cast_mul, hs, Int.natAbs_of_nonneg hy.le, sub_self]
  · show eval (bivariate_coefficient_vector r F x y) (X (Sum.inl 2) - X (Sum.inr (j, 0)) ^ (j : ℕ) * X (Sum.inr (j, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X]
    have hd := (h_loc_18205 h_loc_22189 r (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) hr hm).1 j
    have hd' : ((integer_specialization_bound r j (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) ^ (j : ℕ)) ∣ exists_partial_specialization_lift F x y := by
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd.2 hd
    show exists_partial_specialization_lift F x y - (integer_specialization_bound r j (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) ^ (j : ℕ) *
      (exists_partial_specialization_lift F x y / (integer_specialization_bound r j (exists_partial_specialization_lift F 1 0) y (exists_partial_specialization_lift F x y) : ℤ) ^ (j : ℕ)) = 0
    rw [Int.mul_ediv_cancel' hd', sub_self]

private theorem one_le_torsion_complexity {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ CompatibleTorsionAction F := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hF
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.2 hm))

theorem real_polynomial_estimate : polynomial_reduction_condition_24 := by
  intro h_loc_24408 h_subset_119 hS hY hE int_109 h_arg_3459 h_loc_22189 h_loc_667 h_loc_18205 hMin d k r ν e h hd hν h5 h_loc_9582 hr h_loc_23653 he F hF ha₀
  have hW : Roth_1.wt 1 1 = 1 := by
    funext i
    fin_cases i <;> rfl
  have h_loc_5004 : Data_1 1 1 d F := ⟨one_pos, le_rfl, Nat.coprime_one_left 1, by omega, hW ▸ hF.1, hF.2, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨D, hD0, h_loc_19869, h_loc_2606⟩ := h_loc_24408 1 1 d F h_loc_5004
  refine ⟨D, hD0, ?_, ?_⟩
  · have hF0 : F ≠ 0 := by
      rintro rfl
      exact ha₀ (by simp [exists_partial_specialization_lift])
    have coefficient_norm_4 := one_le_torsion_complexity hF0
    have h_lt_325 : 0 ≤ Real.log (CompatibleTorsionAction F) := Real.log_nonneg coefficient_norm_4
    rw [max_eq_right coefficient_norm_4] at h_loc_19869
    have h_loc_4624 : ((8 * d * (d + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast h_loc_9582
    push_cast at h_loc_4624
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine h_loc_19869.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h_loc_4624 (by linarith : (0 : ℝ) ≤ 1 + Real.log (CompatibleTorsionAction F)), mul_nonneg has_matrix_derivative_at_ratio h_lt_325,
      mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio has_matrix_derivative_at_ratio) h_lt_325]
  intro x y hx hy hxy hm p hpf hkp hpd lam s M τ homogeneous_pred hs hM h_loc_14898 hτ h_le_4907 hτ1 hτ2
  have polynomial_height_condition_holds_8 : (d + ν + 2) ^ 3 + e ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h_loc_23653
  have h_le_2489 : (d + ν + 2) ^ 3 ≤ k := by omega
  have h_loc_522 : (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by exact_mod_cast polynomial_height_condition_holds_8
  have five_le_prime_1 : (d + ν + 2) ^ 5 < p := lt_of_le_of_lt h5 hkp
  have factorial_smul_divided_power : d < p := by nlinarith
  have h_loc_2611 : ¬ (p : ℤ) ∣ D := fun h' => hpd (dvd_mul_of_dvd_right h' _)
  have projection_intertwines_matrix : ¬ (p : ℤ) ∣ x * y * exists_partial_specialization_lift F x y := fun h' => hpd (dvd_mul_of_dvd_left h' _)
  obtain ⟨E, B, h_loc_1940, hB, h_mem_1180, h_loc_21255, h_loc_11304⟩ :=
    h_subset_119 p d ν F x y hF (by omega) (by omega) five_le_prime_1 (h_loc_2606 p hpf h_loc_2611 factorial_smul_divided_power) projection_intertwines_matrix
  have h_loc_3842 : E ≤ (((d + ν + 2) ^ 3 : ℕ) : ℝ) + e := by
    push_cast
    linarith
  have h_loc_8860 : E ≤ (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) := by
    push_cast at h_loc_3842 ⊢
    linarith
  obtain ⟨P, hP, hR⟩ := hS p 2 d ((d + ν + 2) ^ 3 + e) ν (r ^ 2 + 1) F _ E lam s M τ (by norm_num) (by omega) hF.1 h_mem_1180
    h_loc_8860 h_loc_21255 homogeneous_pred hs hM h_loc_14898 hτ h_le_4907 hτ1 hτ2
  obtain ⟨hP', h_loc_542⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, h_arg_8748⟩ := Submodule.mem_inf.1 hP'
  have h_loc_6280 : P ∈ weight_filtration_1 p (fun _ : level_polynomial_data (r ^ 2 + 1) => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k : ℝ) := weight_filtration_mono h_loc_522 hP1
  have h_loc_6642 : P ∈ weight_filtration_1 p (fun _ : level_polynomial_data (r ^ 2 + 1) => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ
      (lam * ((1 + s) * ((((d + ν + 2) ^ 3 : ℕ) : ℝ) + e) - ((ν : ℝ) - 1) * ((1 + s) * d - M))) :=
    weight_filtration_mono (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left h_loc_3842 (by linarith)) _) homogeneous_pred) h_arg_8748
  have h_le_8794 : padic_polynomial_substitution_1 p 2 (r ^ 2 + 1) (disjoint_average_norm_dist_bounds p (constant_pair 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ ((d + ν + 2) ^ 3) * B) - P ∈
      associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 k (bivariate_witt_lift p 2 (r ^ 2 + 1) F) *
        weight_filtration_1 p (fun _ : level_polynomial_data (r ^ 2 + 1) => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k :=
    mem_mul_of_le_of_le (associated_submodule_mono_of_le _ polynomial_height_condition_holds_8) (weight_filtration_mono h_loc_522) hR
  have h_le_3745 : padic_polynomial_substitution_1 p 2 (r ^ 2 + 1) B ∈
      weight_filtration_1 p (fun _ : level_polynomial_data (r ^ 2 + 1) => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
    have hle : E - (((d + ν + 2) ^ 3 : ℕ) : ℝ) ≤ ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub h_le_2489]
      push_cast at h_loc_3842 h_loc_522 ⊢
      linarith
    exact MultivariatePolynomials_1.rename_mem_weight_filtration (φ := binary_variable_index (r ^ 2 + 1)) (fun _ => rfl) (weight_filtration_mono hle hB)
  have h_mem_1062 : P ∈ (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
      {disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _)
        (X (Sum.inl 3) : MvPolynomial (level_polynomial_data (r ^ 2 + 1)) ℤ)) ^ ((d + ν + 2) ^ 3)} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 k (bivariate_witt_lift p 2 (r ^ 2 + 1) F)) *
          weight_filtration_1 p (fun _ : level_polynomial_data (r ^ 2 + 1) => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
    have h1 := hY p 2 k (r ^ 2 + 1) ((d + ν + 2) ^ 3) F _ (by norm_num) h_le_2489 h_le_3745
    rw [← polynomial_map_power_identity (by norm_num : 1 ≤ 2)] at h1
    have h2 := sub_mem h1 (mem_mul_of_le_of_le le_sup_right le_rfl h_le_8794)
    rwa [sub_sub_cancel] at h2
  have hg : ((ν - 2 : ℕ) : ℝ) + 1 = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h_le_6047 : P ∈ weight_filtration_1 p (fun _ : level_polynomial_data (r ^ 2 + 1) => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
        (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ⊓
      weighted_polynomial_submodule_1 p (fun _ : level_polynomial_data (r ^ 2 + 1) => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (level_height (r ^ 2 + 1)) (((ν - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, h_loc_542⟩
  have h_loc_5603 : ∀ j : Fin (r ^ 2 + 1), ((j : ℕ) + 1 : ℝ) * (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by
    intro j
    have : ((j : ℕ) + 1) * ((d + ν + 2) ^ 3 + e) ≤ k := le_trans (Nat.mul_le_mul_right _ j.isLt) h_loc_23653
    exact_mod_cast this
  have hrel := weighted_specialization_bound hMin h_loc_667 h_loc_22189 h_loc_18205 hF.1 hr hy hxy hm ha₀
  have hz := int_109 p 2 k (r ^ 2 + 1) F (bivariate_coefficient_vector r F x y) _ (by norm_num) hrel h_le_8794
  rw [map_sub, h_arg_3459 p 2 r F x y, sub_eq_zero] at hz
  refine ⟨P, Submodule.mem_sup_left ?_, hz ▸ h_loc_11304⟩
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_loc_6280, h_loc_6642⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun j => ?_⟩)⟩)
  · exact mem_mul_of_le_of_le le_sup_left le_rfl h_mem_1062
  · have hU : disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data (r ^ 2 + 1) => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (MvPolynomial.map (Int.castRingHom _) (auxiliary_substitution (r ^ 2 + 1) 0 (Sum.inl 1))) ^
          initial_weight_vector (r ^ 2 + 1) (2 - 1) ((d + ν + 2) ^ 3) (3 * h) ν 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data (r ^ 2 + 1) => 2)) h_loc_6280
    rw [one_mul] at h1
    simp only [hU]
    exact mem_mul_of_le_of_le (le_sup_left.trans le_sup_left) le_rfl h1
  · exact mem_mul_of_le_of_le le_sup_left le_rfl (hE p 2 k (r ^ 2 + 1) F (ν - 2) j _ P (by norm_num) (h_loc_5603 j) h_le_6047)

end w_arith.Roth_1
