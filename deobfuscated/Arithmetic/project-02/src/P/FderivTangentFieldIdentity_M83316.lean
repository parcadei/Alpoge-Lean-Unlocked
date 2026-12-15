import P.ModelLiftingPrinciples_M83199
import P.DirectionalDerivativeMulVariable_M73469
import P.RestrictSeriesDegreeIsHomogeneous_M90990
import P.ExistsArithmeticThreshold_M01441
import P.AdmissibleScale_M16814

noncomputable section

open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
open PolynomialCoordinates MvPolynomialSpecialization_1 PolynomialEvaluation MvPolynomialToPolynomial

namespace SecondDerivativeLinearity

theorem sum_fin_three_complement {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Fin 3 → M) :
    ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), f j = f (i + 1) + f (i + 2) := by
  have hs : ({i}ᶜ : Finset (Fin 3)) = {i + 1, i + 2} := by fin_cases i <;> decide
  rw [hs, Finset.sum_pair (by fin_cases i <;> decide)]

theorem map_eval_three_variables {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem coeff_eq_zero_of_dvd_sum {E : real_matrix_finite_family_condition} {n : ℕ}
    (h : (X none : AdmissibleScale) ^ (n + 1) ∣ X none ^ n * rename some E) : E = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : rename some E = X none * c := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (none : Option projective_monomial_index)))
    rw [hc]; ring
  have h2 := congrArg (aeval (R := ℤ) (fun o : Option projective_monomial_index => o.elim (0 : real_matrix_finite_family_condition) X)) h1
  rw [aeval_rename, map_mul, aeval_X] at h2
  have h3 : ((fun o : Option projective_monomial_index => o.elim (0 : real_matrix_finite_family_condition) X) ∘ some) = X := rfl
  rw [h3, aeval_X_left_apply] at h2
  simpa using h2

def fde_100 (i : Fin 3) (δ : ℕ) (l k : Fin 3) : real_matrix_finite_family_condition :=
  eval (sum_variables_witt_coordinate_lift i) (pderiv l (pderiv k (singular_chart δ)))

theorem singular_chart_substitution {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    (X none : AdmissibleScale) ^ 2 ∣ exists_full_root_presentation i δ u (eval (sum_variables_witt_coordinate_lift i) (singular_chart δ)) ∧
    (X none : AdmissibleScale) ^ 3 ∣ 2 * exists_full_root_presentation i δ u (eval (sum_variables_witt_coordinate_lift i) (singular_chart δ)) -
      X none ^ 2 * rename some (∑ j, ∑ k, (u j : real_matrix_finite_family_condition) * (u k : real_matrix_finite_family_condition) * fde_100 i δ j k) ∧
    ∀ k, k ≠ i → ((X none : AdmissibleScale) ^ 2 ∣ exists_full_root_presentation i δ u (eval (sum_variables_witt_coordinate_lift i) (pderiv k (singular_chart δ))) +
      X none * rename some (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l k) ∧
      (X none : AdmissibleScale) ∣ exists_full_root_presentation i δ u (eval (sum_variables_witt_coordinate_lift i) (pderiv k (singular_chart δ)))) := by
  set s : AdmissibleScale := X none with hs
  set P0 : Fin 3 → AdmissibleScale := fun j => rename some (sum_variables_witt_coordinate_lift i j) with hP0
  set V : Fin 3 → AdmissibleScale := fun j => (u j : AdmissibleScale) with hV
  set B := admissible_scale_chart i δ with h_arg_4920
  have hP : coordinate_scales i u = P0 + s • V := by
    funext j; simp [coordinate_scales, P0, V, s, smul_eq_mul, mul_comm]
  have h_ne_5 : V i = 0 := by simp [V, hu]
  have hξ : sum_variables_witt_coordinate_lift i i = 1 := by simp [sum_variables_witt_coordinate_lift]
  have is_unit_of_matrix_base_change : ∀ p : MvPolynomial (Fin 3) real_matrix_finite_family_condition,
      eval P0 (map (rename (some : projective_monomial_index → Option projective_monomial_index)).toRingHom p) =
        rename some (eval (sum_variables_witt_coordinate_lift i) p) := by
    intro p; exact (map_eval_three_variables (rename (R := ℤ) (some : projective_monomial_index → Option projective_monomial_index)).toRingHom (sum_variables_witt_coordinate_lift i) p).symm
  have hB0 : eval P0 B = 0 := by
    rw [h_arg_4920, admissible_scale_chart, is_unit_of_matrix_base_change, eval_sub_restriction_eq_zero δ _ hξ, map_zero]
  have hB1 : ∀ k, k ≠ i → eval P0 (pderiv k B) = 0 := by
    intro k hk
    rw [h_arg_4920, admissible_scale_chart, pderiv_map, is_unit_of_matrix_base_change, eval_pderiv_sub_restriction_eq_zero δ _ hξ hk, map_zero]
  have submodule_independence : ∀ l k, l ≠ i → k ≠ i → eval P0 (pderiv l (pderiv k B)) = rename some (fde_100 i δ l k) := by
    intro l k hl hk
    rw [h_arg_4920, admissible_scale_chart, pderiv_map, pderiv_map, is_unit_of_matrix_base_change, map_sub, map_sub,
      second_partial_restriction_eq_zero δ _ _ hl hk, sub_zero]
    rfl
  have coefficient_linear_map_3 : ∑ k, V k * eval P0 (pderiv k B) = 0 := Finset.sum_eq_zero fun k _ => by
    by_cases hk : k = i
    · rw [hk, h_ne_5, zero_mul]
    · rw [hB1 k hk, mul_zero]
  have e1 : s ^ 2 ∣ eval (coordinate_scales i u) B := by
    have h := taylor_remainder_mem_span_sq B P0 V s
    rw [Ideal.mem_span_singleton, hB0, coefficient_linear_map_3, mul_zero, sub_zero, sub_zero] at h
    rwa [hP]
  have e2 : ∀ k, k ≠ i → s ∣ eval (coordinate_scales i u) (pderiv k B) := by
    intro k hk
    have h := eval_add_smul_sub_mem_span (pderiv k B) P0 V s
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero] at h
    rwa [hP]
  have spe_100 : ∀ k, k ≠ i → s ^ 2 ∣ eval (coordinate_scales i u) (pderiv k B) -
      s * rename some (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l k) := by
    intro k hk
    have h := taylor_remainder_mem_span_sq (pderiv k B) P0 V s
    have hsum : ∑ l, V l * eval P0 (pderiv l (pderiv k B)) =
        rename some (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, h_ne_5, hu]; simp
      · rw [submodule_independence l k hl hk, map_mul, map_intCast]
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero, hsum] at h
    rwa [hP]
  have finite_prime_condition_of_max_valuation_diff : s ^ 3 ∣ 2 * eval (coordinate_scales i u) B -
      s ^ 2 * rename some (∑ j, ∑ k, (u j : real_matrix_finite_family_condition) * (u k : real_matrix_finite_family_condition) * fde_100 i δ j k) := by
    have h := taylor_remainder_mem_cube B P0 V s
    have hsum : ∑ j, ∑ k, V j * V k * eval P0 (pderiv j (pderiv k B)) =
        rename some (∑ j, ∑ k, (u j : real_matrix_finite_family_condition) * (u k : real_matrix_finite_family_condition) * fde_100 i δ j k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : j = i
      · rw [hj, h_ne_5, hu]; simp
      by_cases hk : k = i
      · rw [hk, h_ne_5, hu]; simp
      rw [submodule_independence j k hj hk, map_mul, map_mul, map_intCast, map_intCast]
    rw [Ideal.mem_span_singleton, hB0, coefficient_linear_map_3, hsum] at h
    rw [hP]; simpa using h
  have hQ : ∑ j, V j * rename some (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l j) =
      rename some (∑ j, ∑ k, (u j : real_matrix_finite_family_condition) * (u k : real_matrix_finite_family_condition) * fde_100 i δ j k) := by
    simp only [V, Fin.sum_univ_three, map_add, map_mul, map_intCast]; ring
  have h_cont_63 := directional_pderiv_sum (i := i) hδ hu
  refine ⟨?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [h_cont_63, pow_two]
    refine dvd_add (dvd_neg.mpr (pow_two s ▸ e1)) (mul_dvd_mul_left s (Finset.dvd_sum fun j _ => ?_))
    by_cases hj : j = i
    · rw [hj, hu]; simp
    · exact dvd_mul_of_dvd_right (e2 j hj) _
  · have hsplit : 2 * exists_full_root_presentation i δ u (eval (sum_variables_witt_coordinate_lift i) (singular_chart δ)) -
        s ^ 2 * rename some (∑ j, ∑ k, (u j : real_matrix_finite_family_condition) * (u k : real_matrix_finite_family_condition) * fde_100 i δ j k) =
        -(2 * eval (coordinate_scales i u) B - s ^ 2 * rename some (∑ j, ∑ k, (u j : real_matrix_finite_family_condition) * (u k : real_matrix_finite_family_condition) * fde_100 i δ j k)) +
        2 * s * ∑ j, V j * (eval (coordinate_scales i u) (pderiv j B) -
          s * rename some (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l j)) := by
      rw [h_cont_63, ← hQ]; simp only [Fin.sum_univ_three, V]; ring
    rw [hsplit]
    refine dvd_add (dvd_neg.mpr finite_prime_condition_of_max_valuation_diff) ?_
    rw [show s ^ 3 = s * s ^ 2 by ring, mul_comm 2 s, mul_assoc]
    refine mul_dvd_mul_left s (dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => ?_) _)
    by_cases hj : j = i
    · rw [hj, h_ne_5]; simp
    · exact dvd_mul_of_dvd_right (spe_100 j hj) _
  · rw [eval_chart_partial_eq_neg hδ u hk]
    have := spe_100 k hk
    rw [show -eval (coordinate_scales i u) (pderiv k (admissible_scale_chart i δ)) + s * rename some (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l k) =
      -(eval (coordinate_scales i u) (pderiv k B) - s * rename some (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l k)) by ring]
    exact dvd_neg.mpr this
  · rw [eval_chart_partial_eq_neg hδ u hk]
    exact dvd_neg.mpr (e2 k hk)


theorem square_dvd_of_linear_expansion {W : Type*} [CommRing W] {s z0 a map_zeta_ratio_inv_action evr_100 determinant_product_equations_of_fintype blm_100 H1 H2 c1 c2 : W}
    (h0 : z0 * a + (map_zeta_ratio_inv_action * evr_100 + determinant_product_equations_of_fintype * blm_100) = 0) (m0 : s ^ 2 ∣ z0) (m1 : s ^ 2 ∣ map_zeta_ratio_inv_action + s * H1)
    (dot_product_singleton_words : s ^ 2 ∣ determinant_product_equations_of_fintype + s * H2) (r1 : s ∣ evr_100 - c1) (r2 : s ∣ blm_100 - c2) :
    s ^ 2 ∣ s * (H1 * c1 + H2 * c2) := by
  have key : s * (H1 * c1 + H2 * c2) = z0 * a + ((map_zeta_ratio_inv_action + s * H1) * evr_100 - s * (H1 * (evr_100 - c1))) +
      ((determinant_product_equations_of_fintype + s * H2) * blm_100 - s * (H2 * (blm_100 - c2))) := by linear_combination -h0
  have hs : s ^ 2 = s * s := pow_two s
  rw [key]
  refine dvd_add (dvd_add (dvd_mul_of_dvd_left m0 _) (dvd_sub (dvd_mul_of_dvd_left m1 _) ?_))
    (dvd_sub (dvd_mul_of_dvd_left dot_product_singleton_words _) ?_)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r1 _)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r2 _)

theorem quadratic_expansion_identity {W : Type*} [CommRing W]
    {s z0 a map_zeta_ratio_inv_action determinant_product_equations_of_fintype residue_bound ad_mul_vec_eq_zero_2 adjoint_mul_vec_zero ad_mul_vec_eq_zero_of_grade_two Q H1 H2 c h_arg_6013 h_arg_119 h_arg_4016 h_arg_7477 : W}
    (h0 : z0 * a + (map_zeta_ratio_inv_action * map_zeta_ratio_inv_action * residue_bound + map_zeta_ratio_inv_action * determinant_product_equations_of_fintype * ad_mul_vec_eq_zero_2 + (determinant_product_equations_of_fintype * map_zeta_ratio_inv_action * adjoint_mul_vec_zero + determinant_product_equations_of_fintype * determinant_product_equations_of_fintype * ad_mul_vec_eq_zero_of_grade_two)) = 0)
    (m0 : s ^ 3 ∣ 2 * z0 - s ^ 2 * Q) (m1 : s ^ 2 ∣ map_zeta_ratio_inv_action + s * H1) (dot_product_singleton_words : s ^ 2 ∣ determinant_product_equations_of_fintype + s * H2)
    (n1 : s ∣ map_zeta_ratio_inv_action) (power_growth_estimate_of_le_pow : s ∣ determinant_product_equations_of_fintype) (bounded_relation_complexity_of_section_coordinate : s ∣ a - c) (h_loc_20027 : s ∣ residue_bound - h_arg_6013) (prime_condition_of_height_bounds : s ∣ ad_mul_vec_eq_zero_2 - h_arg_119)
    (h_loc_18365 : s ∣ adjoint_mul_vec_zero - h_arg_4016) (h_loc_19486 : s ∣ ad_mul_vec_eq_zero_of_grade_two - h_arg_7477) :
    s ^ 3 ∣ s ^ 2 * (Q * c + 2 * (H1 * H1 * h_arg_6013 + H1 * H2 * h_arg_119 + H2 * H1 * h_arg_4016 + H2 * H2 * h_arg_7477)) := by
  have h_loc_9517 : ∀ {x y : W}, s ^ 2 ∣ x → s ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ]; exact mul_dvd_mul hx hy
  have hypersurface_presentation_fst_snd : ∀ {x y : W}, s ∣ x → s ^ 2 ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ']; exact mul_dvd_mul hx hy
  have term : ∀ {coordinate_mul_j_mem_adjoin rational_box_approximation_of_definable_1 h_loc_20801 WeightedPullbackData b β : W}, s ^ 2 ∣ coordinate_mul_j_mem_adjoin + s * h_loc_20801 → s ^ 2 ∣ rational_box_approximation_of_definable_1 + s * WeightedPullbackData → s ∣ rational_box_approximation_of_definable_1 → s ∣ b - β →
      s ^ 3 ∣ -((coordinate_mul_j_mem_adjoin + s * h_loc_20801) * (rational_box_approximation_of_definable_1 * b)) + s * (h_loc_20801 * ((rational_box_approximation_of_definable_1 + s * WeightedPullbackData) * b)) -
        s ^ 2 * (h_loc_20801 * WeightedPullbackData * (b - β)) := by
    intro coordinate_mul_j_mem_adjoin rational_box_approximation_of_definable_1 h_loc_20801 WeightedPullbackData b β hj hk local_test_mul_left norm_leading_coeff_mul_le
    refine dvd_sub (dvd_add (dvd_neg.mpr (h_loc_9517 hj (dvd_mul_of_dvd_left local_test_mul_left _)))
      (hypersurface_presentation_fst_snd (dvd_refl s) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hk _) _))) ?_
    exact h_loc_9517 (dvd_refl _) (dvd_mul_of_dvd_right norm_leading_coeff_mul_le _)
  have key : s ^ 2 * (Q * c + 2 * (H1 * H1 * h_arg_6013 + H1 * H2 * h_arg_119 + H2 * H1 * h_arg_4016 + H2 * H2 * h_arg_7477)) =
      (-((2 * z0 - s ^ 2 * Q) * a) - s ^ 2 * (Q * (a - c))) +
      2 * ((-((map_zeta_ratio_inv_action + s * H1) * (map_zeta_ratio_inv_action * residue_bound)) + s * (H1 * ((map_zeta_ratio_inv_action + s * H1) * residue_bound)) - s ^ 2 * (H1 * H1 * (residue_bound - h_arg_6013))) +
        (-((map_zeta_ratio_inv_action + s * H1) * (determinant_product_equations_of_fintype * ad_mul_vec_eq_zero_2)) + s * (H1 * ((determinant_product_equations_of_fintype + s * H2) * ad_mul_vec_eq_zero_2)) - s ^ 2 * (H1 * H2 * (ad_mul_vec_eq_zero_2 - h_arg_119))) +
        (-((determinant_product_equations_of_fintype + s * H2) * (map_zeta_ratio_inv_action * adjoint_mul_vec_zero)) + s * (H2 * ((map_zeta_ratio_inv_action + s * H1) * adjoint_mul_vec_zero)) - s ^ 2 * (H2 * H1 * (adjoint_mul_vec_zero - h_arg_4016))) +
        (-((determinant_product_equations_of_fintype + s * H2) * (determinant_product_equations_of_fintype * ad_mul_vec_eq_zero_of_grade_two)) + s * (H2 * ((determinant_product_equations_of_fintype + s * H2) * ad_mul_vec_eq_zero_of_grade_two)) - s ^ 2 * (H2 * H2 * (ad_mul_vec_eq_zero_of_grade_two - h_arg_7477)))) := by
    linear_combination 2 * h0
  rw [key]
  refine dvd_add (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left m0 _)) (h_loc_9517 (dvd_refl _) (dvd_mul_of_dvd_right bounded_relation_complexity_of_section_coordinate _)))
    (dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_add (term m1 m1 n1 h_loc_20027) (term m1 dot_product_singleton_words power_growth_estimate_of_le_pow prime_condition_of_height_bounds))
      (term dot_product_singleton_words m1 n1 h_loc_18365)) (term dot_product_singleton_words dot_product_singleton_words power_growth_estimate_of_le_pow h_loc_19486)) _)

theorem sum_two_supported_terms (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → real_matrix_finite_family_condition) :
    ∑ l, (u l : real_matrix_finite_family_condition) * f l = x * f (i + 1) + y * f (i + 2) := by
  subst hu
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem binary_quadratic_sum (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → Fin 3 → real_matrix_finite_family_condition) :
    ∑ j, ∑ k, (u j : real_matrix_finite_family_condition) * (u k : real_matrix_finite_family_condition) * f j k =
      x * (x * f (i + 1) (i + 1) + y * f (i + 1) (i + 2)) +
        y * (x * f (i + 2) (i + 1) + y * f (i + 2) (i + 2)) := by
  simp only [mul_assoc, ← Finset.mul_sum, sum_two_supported_terms i x y u hu]

theorem exists_singular_chart_relation {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : ternary_form_condition δ Δ) (i : Fin 3) :
    ∃ (a : real_matrix_finite_family_condition) (b : Fin 3 → Fin 3 → real_matrix_finite_family_condition),
      value_1 Δ (singular_chart δ) = eval (sum_variables_witt_coordinate_lift i) (singular_chart δ) * a +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (sum_variables_witt_coordinate_lift i) (pderiv j (singular_chart δ)) * eval (sum_variables_witt_coordinate_lift i) (pderiv k (singular_chart δ)) * b j k ∧
      ∀ l ∈ ({i}ᶜ : Finset (Fin 3)), ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
        (if l = m then a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
          (b l j + b j l) * eval (sum_variables_witt_coordinate_lift i) (pderiv m (pderiv j (singular_chart δ))) ∈ indexed_equation_ideal i δ := by
  have hδ1 : 1 ≤ δ := by omega
  have hδ2 : 2 ≤ δ := by omega
  have hj1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hj2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hui : ∀ x y : ℤ, (Pi.single (i + 1) x + Pi.single (i + 2) y : Fin 3 → ℤ) i = 0 := by
    intro x y; simp [hj1.symm, hj2.symm]
  have hD : value_1 Δ (singular_chart δ) ∈ indexed_equation_ideal i δ := by
    have h := sub_truncation_mem_ideal i δ (value_1 Δ (singular_chart δ))
    rwa [chart_invariant_eq_zero hδ1 hΔ, sub_zero] at h
  obtain ⟨a, b, hab⟩ := singular_chart_derivative_relation hD
  rw [sum_fin_three_complement] at hab
  have first : ∀ x y : ℤ,
      ((x : real_matrix_finite_family_condition) * fde_100 i δ (i + 1) (i + 1) + y * fde_100 i δ (i + 2) (i + 1)) * exists_arithmetic_threshold i δ (b (i + 1)) +
      ((x : real_matrix_finite_family_condition) * fde_100 i δ (i + 1) (i + 2) + y * fde_100 i δ (i + 2) (i + 2)) * exists_arithmetic_threshold i δ (b (i + 2)) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with h_arg_6372
    have hu : u i = 0 := hui x y
    obtain ⟨m0, -, dot_product_singleton_words⟩ := singular_chart_substitution hδ1 hu
    have h0 := singular_chart_value_eq_zero hδ1 hΔ hu
    rw [hab] at h0
    simp only [map_add, map_mul] at h0
    have r1 := sub_rename_mem_span i δ u (b (i + 1))
    have r2 := sub_rename_mem_span i δ u (b (i + 2))
    rw [Ideal.mem_span_singleton] at r1 r2
    have hd := square_dvd_of_linear_expansion h0 m0 (dot_product_singleton_words _ hj1).1 (dot_product_singleton_words _ hj2).1 r1 r2
    have h := coeff_eq_zero_of_dvd_sum (n := 1) (E := (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l (i + 1)) * exists_arithmetic_threshold i δ (b (i + 1)) +
      (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l (i + 2)) * exists_arithmetic_threshold i δ (b (i + 2))) (by
        rw [pow_one, map_add, map_mul, map_mul]; exact hd)
    rwa [sum_two_supported_terms i x y u h_arg_6372, sum_two_supported_terms i x y u h_arg_6372] at h
  have hsym : fde_100 i δ (i + 2) (i + 1) = fde_100 i δ (i + 1) (i + 2) := by
    simp only [fde_100]; rw [pderiv_pderiv_comm]
  have dif_105 := chart_second_partial_identity i hδ2
  change fde_100 i δ (i + 1) (i + 1) * fde_100 i δ (i + 2) (i + 2) -
    fde_100 i δ (i + 1) (i + 2) * fde_100 i δ (i + 2) (i + 1) ≠ 0 at dif_105
  have frame_sub_ne_zero := first 1 0
  have h_loc_17818 := first 0 1
  push_cast at frame_sub_ne_zero h_loc_17818
  have hb1 : exists_arithmetic_threshold i δ (b (i + 1)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left dif_105
    linear_combination fde_100 i δ (i + 2) (i + 2) * frame_sub_ne_zero - fde_100 i δ (i + 1) (i + 2) * h_loc_17818
  have hb2 : exists_arithmetic_threshold i δ (b (i + 2)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left dif_105
    linear_combination fde_100 i δ (i + 1) (i + 1) * h_loc_17818 - fde_100 i δ (i + 2) (i + 1) * frame_sub_ne_zero
  have hm1 : b (i + 1) ∈ indexed_equation_ideal i δ := by
    have h := sub_truncation_mem_ideal i δ (b (i + 1)); rwa [hb1, sub_zero] at h
  have par_101 : b (i + 2) ∈ indexed_equation_ideal i δ := by
    have h := sub_truncation_mem_ideal i δ (b (i + 2)); rwa [hb2, sub_zero] at h
  obtain ⟨h_loc_8021, h_le_6287, h_le_1699⟩ := singular_chart_derivative_relation hm1
  obtain ⟨h_loc_8104, h_le_977, h_loc_2926⟩ := singular_chart_derivative_relation par_101
  rw [sum_fin_three_complement] at h_le_1699 h_loc_2926
  obtain ⟨a', b', h_mem_1416⟩ : ∃ (a' : real_matrix_finite_family_condition) (b' : Fin 3 → Fin 3 → real_matrix_finite_family_condition),
      value_1 Δ (singular_chart δ) = eval (sum_variables_witt_coordinate_lift i) (singular_chart δ) * a' +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (sum_variables_witt_coordinate_lift i) (pderiv j (singular_chart δ)) * eval (sum_variables_witt_coordinate_lift i) (pderiv k (singular_chart δ)) * b' j k := by
    refine ⟨a + eval (sum_variables_witt_coordinate_lift i) (pderiv (i + 1) (singular_chart δ)) * h_loc_8021 +
      eval (sum_variables_witt_coordinate_lift i) (pderiv (i + 2) (singular_chart δ)) * h_loc_8104,
      fun j k => if j = i + 1 then h_le_6287 k else h_le_977 k, ?_⟩
    simp only [sum_fin_three_complement, h12.symm, ↓reduceIte]
    rw [hab, h_le_1699, h_loc_2926]; ring
  refine ⟨a', b', h_mem_1416, ?_⟩
  have second : ∀ x y : ℤ,
      ((x : real_matrix_finite_family_condition) * (x * fde_100 i δ (i + 1) (i + 1) + y * fde_100 i δ (i + 1) (i + 2)) +
        y * (x * fde_100 i δ (i + 2) (i + 1) + y * fde_100 i δ (i + 2) (i + 2))) * exists_arithmetic_threshold i δ a' +
      2 * (((x : real_matrix_finite_family_condition) * fde_100 i δ (i + 1) (i + 1) + y * fde_100 i δ (i + 2) (i + 1)) *
          ((x : real_matrix_finite_family_condition) * fde_100 i δ (i + 1) (i + 1) + y * fde_100 i δ (i + 2) (i + 1)) * exists_arithmetic_threshold i δ (b' (i + 1) (i + 1)) +
        ((x : real_matrix_finite_family_condition) * fde_100 i δ (i + 1) (i + 1) + y * fde_100 i δ (i + 2) (i + 1)) *
          ((x : real_matrix_finite_family_condition) * fde_100 i δ (i + 1) (i + 2) + y * fde_100 i δ (i + 2) (i + 2)) * exists_arithmetic_threshold i δ (b' (i + 1) (i + 2)) +
        ((x : real_matrix_finite_family_condition) * fde_100 i δ (i + 1) (i + 2) + y * fde_100 i δ (i + 2) (i + 2)) *
          ((x : real_matrix_finite_family_condition) * fde_100 i δ (i + 1) (i + 1) + y * fde_100 i δ (i + 2) (i + 1)) * exists_arithmetic_threshold i δ (b' (i + 2) (i + 1)) +
        ((x : real_matrix_finite_family_condition) * fde_100 i δ (i + 1) (i + 2) + y * fde_100 i δ (i + 2) (i + 2)) *
          ((x : real_matrix_finite_family_condition) * fde_100 i δ (i + 1) (i + 2) + y * fde_100 i δ (i + 2) (i + 2)) * exists_arithmetic_threshold i δ (b' (i + 2) (i + 2))) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with h_arg_6372
    have hu : u i = 0 := hui x y
    obtain ⟨-, m1, dot_product_singleton_words⟩ := singular_chart_substitution hδ1 hu
    have h0 := singular_chart_value_eq_zero hδ1 hΔ hu
    rw [h_mem_1416] at h0
    simp only [sum_fin_three_complement, map_add, map_mul] at h0
    have bounded_relation_complexity_of_section_coordinate := sub_rename_mem_span i δ u a'
    have h_loc_20027 := sub_rename_mem_span i δ u (b' (i + 1) (i + 1))
    have prime_condition_of_height_bounds := sub_rename_mem_span i δ u (b' (i + 1) (i + 2))
    have h_loc_18365 := sub_rename_mem_span i δ u (b' (i + 2) (i + 1))
    have h_loc_19486 := sub_rename_mem_span i δ u (b' (i + 2) (i + 2))
    rw [Ideal.mem_span_singleton] at bounded_relation_complexity_of_section_coordinate h_loc_20027 prime_condition_of_height_bounds h_loc_18365 h_loc_19486
    have hd := quadratic_expansion_identity h0 m1 (dot_product_singleton_words _ hj1).1 (dot_product_singleton_words _ hj2).1 (dot_product_singleton_words _ hj1).2 (dot_product_singleton_words _ hj2).2 bounded_relation_complexity_of_section_coordinate h_loc_20027 prime_condition_of_height_bounds h_loc_18365 h_loc_19486
    have h := coeff_eq_zero_of_dvd_sum (n := 2)
      (E := (∑ j, ∑ k, (u j : real_matrix_finite_family_condition) * (u k : real_matrix_finite_family_condition) * fde_100 i δ j k) * exists_arithmetic_threshold i δ a' +
        2 * ((∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l (i + 1)) * (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l (i + 1)) *
              exists_arithmetic_threshold i δ (b' (i + 1) (i + 1)) +
            (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l (i + 1)) * (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l (i + 2)) *
              exists_arithmetic_threshold i δ (b' (i + 1) (i + 2)) +
            (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l (i + 2)) * (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l (i + 1)) *
              exists_arithmetic_threshold i δ (b' (i + 2) (i + 1)) +
            (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l (i + 2)) * (∑ l, (u l : real_matrix_finite_family_condition) * fde_100 i δ l (i + 2)) *
              exists_arithmetic_threshold i δ (b' (i + 2) (i + 2)))) (by
        simp only [map_add, map_mul, map_ofNat]; exact hd)
    rwa [binary_quadratic_sum i x y u h_arg_6372, sum_two_supported_terms i x y u h_arg_6372,
      sum_two_supported_terms i x y u h_arg_6372] at h
  have h_loc_20374 := second 1 0
  have h_loc_20178 := second 0 1
  have h_loc_24256 := second 1 1
  push_cast at h_loc_20374 h_loc_20178 h_loc_24256
  rw [hsym] at h_loc_20374 h_loc_20178 h_loc_24256 dif_105
  have hM : fde_100 i δ (i + 1) (i + 1) * ((exists_arithmetic_threshold i δ (b' (i + 1) (i + 1)) + exists_arithmetic_threshold i δ (b' (i + 1) (i + 1))) *
        fde_100 i δ (i + 1) (i + 2) + (exists_arithmetic_threshold i δ (b' (i + 1) (i + 2)) + exists_arithmetic_threshold i δ (b' (i + 2) (i + 1))) *
        fde_100 i δ (i + 2) (i + 2)) +
      fde_100 i δ (i + 1) (i + 2) * (exists_arithmetic_threshold i δ a' + (exists_arithmetic_threshold i δ (b' (i + 2) (i + 1)) + exists_arithmetic_threshold i δ (b' (i + 1) (i + 2))) *
        fde_100 i δ (i + 1) (i + 2) + (exists_arithmetic_threshold i δ (b' (i + 2) (i + 2)) + exists_arithmetic_threshold i δ (b' (i + 2) (i + 2))) *
        fde_100 i δ (i + 2) (i + 2)) = 0 := by
    have h2 : (2 : real_matrix_finite_family_condition) * (fde_100 i δ (i + 1) (i + 1) * ((exists_arithmetic_threshold i δ (b' (i + 1) (i + 1)) + exists_arithmetic_threshold i δ (b' (i + 1) (i + 1))) *
        fde_100 i δ (i + 1) (i + 2) + (exists_arithmetic_threshold i δ (b' (i + 1) (i + 2)) + exists_arithmetic_threshold i δ (b' (i + 2) (i + 1))) *
        fde_100 i δ (i + 2) (i + 2)) +
      fde_100 i δ (i + 1) (i + 2) * (exists_arithmetic_threshold i δ a' + (exists_arithmetic_threshold i δ (b' (i + 2) (i + 1)) + exists_arithmetic_threshold i δ (b' (i + 1) (i + 2))) *
        fde_100 i δ (i + 1) (i + 2) + (exists_arithmetic_threshold i δ (b' (i + 2) (i + 2)) + exists_arithmetic_threshold i δ (b' (i + 2) (i + 2))) *
        fde_100 i δ (i + 2) (i + 2))) = 0 := by
      linear_combination h_loc_24256 - h_loc_20374 - h_loc_20178
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hcompl : ∀ l : Fin 3, l ≠ i → l = i + 1 ∨ l = i + 2 := by fin_cases i <;> decide
  have hh : ∀ m j, eval (sum_variables_witt_coordinate_lift i) (pderiv m (pderiv j (singular_chart δ))) = fde_100 i δ m j := fun _ _ => rfl
  intro l hl m hm
  rw [Finset.mem_compl, Finset.mem_singleton] at hl hm
  have hX := sub_truncation_mem_ideal i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
    (b' l j + b' j l) * eval (sum_variables_witt_coordinate_lift i) (pderiv m (pderiv j (singular_chart δ))))
  suffices hz : exists_arithmetic_threshold i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      (b' l j + b' j l) * eval (sum_variables_witt_coordinate_lift i) (pderiv m (pderiv j (singular_chart δ)))) = 0 by
    rwa [hz, sub_zero] at hX
  rw [map_add, map_sum, apply_ite (exists_arithmetic_threshold i δ), map_zero, sum_fin_three_complement]
  simp only [map_mul, map_add]
  rw [second_partial_singular_chart_eval hδ1 hm hj1, second_partial_singular_chart_eval hδ1 hm hj2, hh, hh]
  rcases hcompl l hl with rfl | rfl <;> rcases hcompl m hm with rfl | rfl
  · rw [ite_eq_left rfl]
    refine (mul_eq_zero.mp ?_).resolve_left dif_105
    linear_combination fde_100 i δ (i + 2) (i + 2) * h_loc_20374 - fde_100 i δ (i + 1) (i + 2) * hM
  · rw [ite_eq_right h12, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left dif_105
    linear_combination fde_100 i δ (i + 2) (i + 2) * hM - fde_100 i δ (i + 1) (i + 2) * h_loc_20178
  · rw [ite_eq_right h12.symm]
    refine (mul_eq_zero.mp ?_).resolve_left dif_105
    linear_combination fde_100 i δ (i + 1) (i + 1) * hM - fde_100 i δ (i + 1) (i + 2) * h_loc_20374
  · rw [ite_eq_left rfl, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left dif_105
    linear_combination fde_100 i δ (i + 1) (i + 1) * h_loc_20178 - fde_100 i δ (i + 1) (i + 2) * hM

end SecondDerivativeLinearity

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
