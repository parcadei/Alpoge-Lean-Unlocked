import P.ProjectiveImageCriterion_M41258
import P.BivariateBoundsOfWeightedBounds_M41634
import P.ResultantEqAevalHomogeneousResultant_M54425
import P.ModularSizeMulLe_M13524
import P.FiveCoordinateWeightBound_M85641
import P.PolynomialSizeBoundSpec_M80254
import P.UniformIntegralityConditionHolds_M68459

noncomputable section
namespace w_arith.IntegralPoints_1.AllDegrees_1
open NumberField Polynomial Ari_102 integral_point_valuation_reduction
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open D (ternary_coefficient_matrix_1 shifted_polynomial_family ternary_coefficient_matrix_map degree_add_rank_le_of_dvd le_gcd_degree_add_rank)
open translated_modular_norm (lie_hom_of_commutator)
open AllDegreesForm_1 (uniform_integrality_condition_holds)

theorem degree_and_height_bound : degree_and_coeff_height_bound := degree_and_coeff_height_bound_of_estimate polynomial_size_bound_spec

theorem number_field_extension_condition_121 : dedekind_field_condition_48 := by
  intro n N F _ _ A B L h_ne_zero_861 hAn h_le_952 hA hB hR
  classical
  have hz : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by simp [lie_hom_of_commutator, house]
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left _ _)) (hA 0)
  set M := ternary_coefficient_matrix_1 n A.natDegree A B with hM
  have hMb : ∀ i j, lie_hom_of_commutator (M i j) ≤ L := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hM, ternary_coefficient_matrix_1, Matrix.of_apply, shifted_polynomial_family, Fin.addCases_left]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hA _
      · rw [hz]; exact hL
    | right j =>
      simp only [hM, ternary_coefficient_matrix_1, Matrix.of_apply, shifted_polynomial_family, Fin.addCases_right]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hB _
      · rw [hz]; exact hL
  obtain ⟨E₁, h_loc_9427, hl₁, hK₁⟩ := uniform_integrality_condition_holds F _ _ M L hL hMb
  set M₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => A.coeff A.natDegree with h_loc_3537
  obtain ⟨E₂, h_loc_11752, hl₂, hK₂⟩ := uniform_integrality_condition_holds F 1 1 M₀ L hL fun _ _ => hA _
  have inj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  refine ⟨E₁ * E₂, mul_ne_zero h_loc_9427 h_loc_11752, ?_, fun K _ φ hE => ?_⟩
  · have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm : ((n + A.natDegree : ℕ) : ℝ) ≤ 2 * n := by
      have : (A.natDegree : ℝ) ≤ n := by exact_mod_cast hAn
      push_cast; linarith
    have hm0 : (0 : ℝ) ≤ ((n + A.natDegree : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((n + A.natDegree : ℕ) : ℝ) = m at hl₁ hm hm0
    have g₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + m + 1 by positivity)
    have g₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    have four_mul_sq_le_size : 0 ≤ (n : ℝ) * L := mul_nonneg form_nonneg_of_mem hL
    have b₁ : L + Real.log (m + m + 1) ≤ 4 * (n + 1) * (1 + L) := by nlinarith
    have b₂ : L + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ 4 * (n + 1) * (1 + L) := by
      push_cast at g₂ ⊢; nlinarith
    have c₁ : lie_hom_of_commutator E₁ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₁.trans (mul_le_mul_of_nonneg_left b₁ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have c₂ : lie_hom_of_commutator E₂ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₂.trans (mul_le_mul_of_nonneg_left b₂ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
    have e : (0 : ℝ) ≤ (n + 1) ^ 2 * (1 + L) := by positivity
    calc lie_hom_of_commutator (E₁ * E₂) ≤ lie_hom_of_commutator E₁ + lie_hom_of_commutator E₂ := modular_size_mul_le _ _
      _ ≤ 32 * ((n + 1) ^ 2 * (1 + L)) := by linarith
      _ ≤ 50 * (n + 1) ^ 2 * (1 + L) := by linarith
  · rw [map_mul] at hE
    have hlc : φ (A.coeff A.natDegree) ≠ 0 := by
      intro h0
      have hr := hK₂ K φ (right_ne_zero_of_mul hE)
      have house_zero_2 : M₀.map φ = 0 := by
        ext i j
        simp only [h_loc_3537, Matrix.map_apply, Matrix.of_apply, h0, Matrix.zero_apply]
      have hunit : IsUnit (M₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ inj).2 (leadingCoeff_ne_zero.2 h_ne_zero_861))
      rw [house_zero_2, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have exists_weighted_homogeneous_monic_relation : (A.map φ).natDegree = A.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc
    have eva_108 : A.map φ ≠ 0 := fun h0 => hlc (by rw [← coeff_map, h0, coeff_zero])
    refine ⟨eva_108, fun h h₁ h₂ => ?_⟩
    have k₁ := degree_add_rank_le_of_dvd (e := n) exists_weighted_homogeneous_monic_relation.le eva_108 (natDegree_map_le.trans h_le_952) h₁ h₂
    have k₂ := le_gcd_degree_add_rank (e := n) (φ := B.map (algebraMap (𝓞 F) F))
      (natDegree_map_eq_of_injective inj A) ((Polynomial.map_ne_zero_iff inj).2 h_ne_zero_861) (natDegree_map_le.trans h_le_952)
    have k₃ := hR _ (gcd_dvd_right _ _) (gcd_dvd_left _ _)
    have k₄ := hK₁ K φ (left_ne_zero_of_mul hE)
    rw [hM, ternary_coefficient_matrix_map, ternary_coefficient_matrix_map] at k₄
    omega

open IntegralPoints_1.irreducible_reduction_exception_bound number_field_polynomial_hypothesis_2 in
theorem dedekind_arithmetic_criterion_1 : irreducible_reduction_exception_bound := by
  have h0 := D.polynomial_field_ring_result
  have hp := D.polynomial_field_result
  intro a N F _ _ rational_matrix_algebra_extension_condition Λ ha hN h_ne_zero_631 hB hirr
  have hΛ : 0 ≤ Λ := hB.nonneg_of_invariant_approximation
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.degree_cutoff_2 a N := Nat.succ_le_of_lt (by unfold D.degree_cutoff_2; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.degree_cutoff_2 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.degree_cutoff_2 a N); linarith
  have h_ne_zero_111 : D.to_iterated_polynomial (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N rational_matrix_algebra_extension_condition) = rational_matrix_algebra_extension_condition := to_iterated_homogeneous_substitution h_ne_zero_631.deg.le h_ne_zero_631.wt
  obtain ⟨h_arg_9349, h_arg_2953⟩ := D.number_field_polynomial_bound_holds_7 a N F (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N rational_matrix_algebra_extension_condition) Λ hΛ (weighted_monic_of_rank_one_bounds h_ne_zero_631) (hB.exists_homogeneous_substitution a N)
  rw [h_ne_zero_111] at h_arg_9349 h_arg_2953
  obtain ⟨h_arg_1867, h_le_6110, h_arg_7948, h_arg_9307⟩ := uniform_integrality_condition_holds F _ _ (D.bivariate_coefficient_matrix a N rational_matrix_algebra_extension_condition) _ hl h_arg_9349
  obtain ⟨MultivariatePolynomialRelations, h_arg_5231, h_arg_7690, h_arg_12604⟩ := uniform_integrality_condition_holds F _ _ (D.bivariate_coefficient_matrix_1 a N rational_matrix_algebra_extension_condition) _ hl h_arg_2953
  have h_loc_23403 := h_ne_zero_631.map (algebraMap (𝓞 F) F)
  obtain ⟨h_arg_5475, h_arg_9501⟩ := h0 D.field_independence_property F N (up rational_matrix_algebra_extension_condition) h_loc_23403.monic h_loc_23403.deg hN1 hirr
  obtain ⟨h_arg_3784, -, h_arg_4862, -⟩ := D.field_linear_independence a N (𝓞 F) rational_matrix_algebra_extension_condition F (algebraMap (𝓞 F) F) hN1 (bivariate_bounds_of_weighted_bounds h_loc_23403)
  have submodule_dimension := h_arg_3784 fun u w hu _ hR => h_arg_5475 u w hu.1 hR
  have h_loc_7950 := h_arg_4862 fun x y _ hy hxy => h_arg_9501 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_arg_1867 * MultivariatePolynomialRelations, mul_ne_zero h_le_6110 h_arg_5231, ?_, ?_⟩
  · have norm_leading_coeff_mul_le := fun m n => D.weighted_logarithmic_degree_bound 1 m n _ Λ hΛ hC
    simp only [Nat.cast_one, one_mul] at norm_leading_coeff_mul_le
    calc lie_hom_of_commutator (h_arg_1867 * MultivariatePolynomialRelations) ≤ lie_hom_of_commutator h_arg_1867 + lie_hom_of_commutator MultivariatePolynomialRelations := modular_size_mul_le _ _
      _ ≤ _ := add_le_add (h_arg_7948.trans (norm_leading_coeff_mul_le _ _)) (h_arg_7690.trans (norm_leading_coeff_mul_le _ _))
      _ = (D.logarithmic_degree_bound_parameter a N 1 : ℝ) * (1 + Λ) := by unfold D.logarithmic_degree_bound_parameter; push_cast; ring
      _ ≤ exists_valuation_adapted_coordinates a N 1 ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold exists_valuation_adapted_coordinates
          exact_mod_cast polynomial_degree_bound_le_pow (d := 1) ha hN
  · intro p _ φ h_loc_19534 h_lt_359
    rw [map_mul] at h_loc_19534
    have rR := h_arg_9307 (padic_matrix_set_transform p) φ (left_ne_zero_of_mul h_loc_19534)
    have coordinate_relation_splitting := h_arg_12604 (padic_matrix_set_transform p) φ (right_ne_zero_of_mul h_loc_19534)
    have hlo_121 := h_ne_zero_631.map φ
    obtain ⟨-, h_arg_5604, -, h_arg_4244⟩ := D.field_linear_independence a N (𝓞 F) rational_matrix_algebra_extension_condition (padic_matrix_set_transform p) φ hN1 (bivariate_bounds_of_weighted_bounds hlo_121)
    by_contra hni
    rw [hlo_121.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, eq_zero_of_rat_mul_integral, hg0⟩ := hni fun h1 => by
      have := hlo_121.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨h_ne_zero_260, h_mem_2233⟩ := hp D.curve_field_criterion_holds (padic_matrix_set_transform p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      hlo_121.deg h_lt_359 (differential_height_of_rank_one_bounds hlo_121)
    rcases h_mem_2233 with ⟨u, w, hu, hw', hR, eva_108⟩ | ⟨x, y, hx, hy, hxy, eva_108⟩
    · have := h_arg_5604 h_ne_zero_260 u w hu hw' hR eva_108; omega
    · have := h_arg_4244 x y hx hy hxy eva_108; omega

theorem iterated_derivative_bound_holds : iterated_derivative_bound := by
  intro a N l F _ _ rational_matrix_algebra_extension_condition m0 z Λ L hS hD hirr hB hl hm0 h_loc_8439 hz2 hx0 hw0 h_arg_1259 hdisc hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h_le_3902 : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have h_lt_325 : 0 ≤ L := (translated_modular_norm.integer_invariant_nonneg _).trans h_loc_8439
  obtain ⟨h_lt_921, hBD, h_lt_646⟩ := exists_adapted_coordinates_and_inverse_data hS hB hl ha hN
  have h_le_6221 : (derivative rational_matrix_algebra_extension_condition).natDegree ≤ N := (natDegree_derivative_le _).trans (by rw [hS.deg]; omega)
  obtain ⟨h_mem_1346, h_loc_13737⟩ := degree_and_height_bound a N F rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) (2 * Λ + exists_valuation_adapted_coordinates a N 1) ha hN hS h_le_6221
    (nat_degree_coeff_derivative_le hS) h_lt_646 hBD
  obtain ⟨h_loc_8252, hBc⟩ := degree_and_height_bound a N F rational_matrix_algebra_extension_condition (bivariate_polynomial_transform_1 l rational_matrix_algebra_extension_condition) (2 * Λ + exists_valuation_adapted_coordinates a N 1) ha hN hS
    (transformed_degree_le hS l) (transformed_coeff_degree_le hS l) h_lt_646 h_lt_921
  obtain ⟨A, h_arg_14139⟩ : ∃ A, A = isi_100 rational_matrix_algebra_extension_condition (derivative rational_matrix_algebra_extension_condition) := ⟨_, rfl⟩
  obtain ⟨B, h_arg_4920⟩ : ∃ B, B = isi_100 rational_matrix_algebra_extension_condition (bivariate_polynomial_transform_1 l rational_matrix_algebra_extension_condition) := ⟨_, rfl⟩
  obtain ⟨residue_subspace_relation, h_arg_4337⟩ : ∃ residue_subspace_relation : ℝ, residue_subspace_relation = exists_valuation_adapted_coordinates a N 1 ^ 4 * (1 + (2 * Λ + exists_valuation_adapted_coordinates a N 1)) := ⟨_, rfl⟩
  rw [← h_arg_14139] at h_mem_1346 h_loc_13737
  rw [← h_arg_4920] at h_loc_8252 hBc
  rw [← h_arg_4337] at h_loc_13737 hBc
  have h_loc_19825 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      A.map ψ = isi_100 (rational_matrix_algebra_extension_condition.map (mapRingHom ψ)) (derivative (rational_matrix_algebra_extension_condition.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [h_arg_14139, map_prime_local_construction ψ hS.monic, derivative_map]
  have h_loc_19004 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      B.map ψ = isi_100 (rational_matrix_algebra_extension_condition.map (mapRingHom ψ))
        ((l : K[X][X]) * derivative (rational_matrix_algebra_extension_condition.map (mapRingHom ψ)) - D.det_eq_vandermonde_sum (rational_matrix_algebra_extension_condition.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [h_arg_4920, map_prime_local_construction ψ hS.monic, map_derivative_difference]
    rfl
  have h_ne_zero_861 : A ≠ 0 := by
    intro h
    have e := h_loc_19825 F (algebraMap (𝓞 F) F)
    rw [h, Polynomial.map_zero] at e
    exact hD.ne e.symm
  obtain ⟨decode_assignment, number_field_polynomial_4, h_arg_9541, h_arg_13089⟩ := number_field_extension_condition_121 (a * N ^ 2) N F A B residue_subspace_relation h_ne_zero_861 h_mem_1346 h_loc_8252 h_loc_13737 hBc (by
    intro h h1 h2
    have e1 := h_loc_19825 F (algebraMap (𝓞 F) F)
    have e2 := h_loc_19004 F (algebraMap (𝓞 F) F)
    rw [e1] at h1
    rw [e2] at h2
    have key : h.natDegree + N < (isi_100 (rational_matrix_algebra_extension_condition.map (mapRingHom (algebraMap (𝓞 F) F)))
        (derivative (rational_matrix_algebra_extension_condition.map (mapRingHom (algebraMap (𝓞 F) F))))).natDegree := hD.R h h1 h2
    rw [← e1, natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 F) F)] at key
    exact key)
  obtain ⟨E2, double_block_equiv_1, h_arg_2556, h_arg_7145⟩ := dedekind_arithmetic_criterion_1 a N F rational_matrix_algebra_extension_condition Λ ha hN hS hB hirr
  obtain ⟨evaluation_hom_condition, h_loc_17854⟩ : ∃ evaluation_hom_condition : 𝓞 F,
      evaluation_hom_condition = ∑ j ∈ Finset.range (a * N ^ 2 + 1), A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j)) := ⟨_, rfl⟩
  have h_ne_zero_766 : algebraMap (𝓞 F) F (z 2) ≠ 0 := fun h =>
    hw0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).1 h)
  have h_ne_zero_444 : evaluation_hom_condition ≠ 0 := by
    intro h
    have e := weighted_sum_eq_scaled_eval (algebraMap (𝓞 F) F) A h_mem_1346 (2 * N) (z 0) (z 2) h_ne_zero_766
    rw [← h_loc_17854, h, map_zero, h_loc_19825 F (algebraMap (𝓞 F) F)] at e
    rcases mul_eq_zero.1 e.symm with h1 | h1
    · exact pow_ne_zero _ h_ne_zero_766 h1
    · exact hdisc h1
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb1 : exists_valuation_adapted_coordinates a N 1 = 30 * ((a : ℝ) * N ^ 2) := by unfold exists_valuation_adapted_coordinates; push_cast; ring
  have h_loc_1084 : residue_subspace_relation = (30 * ((a : ℝ) * N ^ 2)) ^ 4 * (1 + (2 * Λ + 30 * ((a : ℝ) * N ^ 2))) := by rw [h_arg_4337, hb1]
  have h_le_5997 : 0 ≤ residue_subspace_relation := by rw [h_loc_1084]; exact mul_nonneg (by positivity) (by positivity)
  have h_loc_6227 : lie_hom_of_commutator (z 2) ≤ L := by nlinarith [translated_modular_norm.integer_invariant_nonneg (z 2)]
  have h_loc_5629 : ∀ j ∈ Finset.range (a * N ^ 2 + 1),
      lie_hom_of_commutator (A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j))) ≤ residue_subspace_relation + ((a : ℝ) * N ^ 2) * L := by
    intro j hj
    have hj' : j ≤ a * N ^ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := modular_size_mul_le (A.coeff j * z 0 ^ j) (z 2 ^ (2 * N * (a * N ^ 2 - j)))
    have h2 := modular_size_mul_le (A.coeff j) (z 0 ^ j)
    have h3 := height_pow_le_mul (z 0) j
    have h4 := height_pow_le_mul (z 2) (2 * N * (a * N ^ 2 - j))
    have h5 := h_loc_13737 j
    have hcast : ((2 * N * (a * N ^ 2 - j) : ℕ) : ℝ) * lie_hom_of_commutator (z 2) =
        ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * lie_hom_of_commutator (z 2)) := by push_cast; ring
    have abv_100 : ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * lie_hom_of_commutator (z 2)) ≤ ((a * N ^ 2 - j : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_left hz2 (Nat.cast_nonneg _)
    have h7 : (j : ℝ) * lie_hom_of_commutator (z 0) ≤ j * L := mul_le_mul_of_nonneg_left h_loc_8439 (Nat.cast_nonneg _)
    have h_loc_9582 : ((a * N ^ 2 - j : ℕ) : ℝ) * L + (j : ℝ) * L = ((a : ℝ) * N ^ 2) * L := by
      rw [Nat.cast_sub hj']; push_cast; ring
    linarith
  have h_le_4662 : lie_hom_of_commutator evaluation_hom_condition ≤ residue_subspace_relation + ((a : ℝ) * N ^ 2) * L + ((a : ℝ) * N ^ 2 + 1) := by
    have analytic_polynomial_condition_of_special_linear : 0 ≤ residue_subspace_relation + ((a : ℝ) * N ^ 2) * L := by positivity
    have := D.log_house_sum_le_1 _ _ analytic_polynomial_condition_of_special_linear h_loc_5629
    rw [Finset.card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at this
    rw [h_loc_17854]
    exact this
  have hlo_110 : (4 : ℝ) ≤ (a : ℝ) * N ^ 2 := by nlinarith
  have hfin := fac_100 (e := 1) hlo_110 le_rfl h_le_3902 h_lt_325 h_loc_1084
  simp only [mul_one, one_mul] at hfin
  push_cast at h_arg_9541
  refine ⟨decode_assignment * E2 * (z 0 * (z 2 * (m0 * evaluation_hom_condition))),
    mul_ne_zero (mul_ne_zero number_field_polynomial_4 double_block_equiv_1) (mul_ne_zero hx0 (mul_ne_zero hw0 (mul_ne_zero h_arg_1259 h_ne_zero_444))), ?_, ?_⟩
  · rw [hb1] at h_arg_2556 ⊢
    linarith [modular_size_mul_le (decode_assignment * E2) (z 0 * (z 2 * (m0 * evaluation_hom_condition))), modular_size_mul_le decode_assignment E2, modular_size_mul_le (z 0) (z 2 * (m0 * evaluation_hom_condition)),
      modular_size_mul_le (z 2) (m0 * evaluation_hom_condition), modular_size_mul_le m0 evaluation_hom_condition]
  · intro p _ σ h_loc_18412 h_lt_359
    obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓞 F →+* padic_matrix_set_transform p, ψ = (D.witt_constant_coeff_1 (p := p) (K := padic_matrix_set_transform p)).comp σ := ⟨_, rfl⟩
    have h_loc_18357 : ∀ u, ψ u = D.witt_constant_coeff_1 (σ u) := fun u => by rw [hψ]; rfl
    have hM : ψ (decode_assignment * E2 * (z 0 * (z 2 * (m0 * evaluation_hom_condition)))) ≠ 0 := by
      rw [h_loc_18357]; exact (h_loc_18412.map D.witt_constant_coeff_1).ne_zero
    simp only [map_mul, mul_ne_zero_iff] at hM
    obtain ⟨⟨h_arg_13721, h_arg_8014⟩, h_loc_14498, h_loc_18546, h_loc_14175, h_loc_20481⟩ := hM
    obtain ⟨h_loc_15209, h_iff_37⟩ := h_arg_13089 (padic_matrix_set_transform p) ψ h_arg_13721
    have hlo_121 : (rational_matrix_algebra_extension_condition.map (mapRingHom σ)).map (mapRingHom (D.witt_constant_coeff_1 (p := p) (K := padic_matrix_set_transform p))) = rational_matrix_algebra_extension_condition.map (mapRingHom ψ) := by
      rw [hψ]; exact map_map_ring_hom_comp σ _ rational_matrix_algebra_extension_condition
    refine ⟨rank_one_bounds_map σ hS, ?_, ?_, ?_, h_loc_18357 _ ▸ h_loc_14498, h_loc_18357 _ ▸ h_loc_18546, h_loc_18357 _ ▸ h_loc_14175, ?_⟩
    · rw [hlo_121]
      exact ⟨ha, hN, rank_one_bounds_map ψ hS, by rw [← h_loc_19825 (padic_matrix_set_transform p) ψ]; exact h_loc_15209,
        fun h h1 h2 => by rw [← h_loc_19825 (padic_matrix_set_transform p) ψ] at h1 ⊢; rw [← h_loc_19004 (padic_matrix_set_transform p) ψ] at h2; exact h_iff_37 h h1 h2⟩
    · rw [hlo_121]; exact h_arg_7145 p ψ h_arg_8014 h_lt_359
    · rw [hlo_121, ← h_loc_19825 (padic_matrix_set_transform p) ψ, ← h_loc_18357, ← h_loc_18357]
      have e := weighted_sum_eq_scaled_eval ψ A h_mem_1346 (2 * N) (z 0) (z 2) h_loc_18546
      rw [← h_loc_17854] at e
      intro h0
      apply h_loc_20481
      rw [e, h0, mul_zero]
    · intro q
      rw [multivariate_polynomial_estimate_2 a N (𝓞 F) (WittVector p (padic_matrix_set_transform p)) σ rational_matrix_algebra_extension_condition m0 q, show (fun i => σ (z i)) = σ ∘ z from rfl,
        ← map_eval_2, hrel q, map_zero]

end w_arith.IntegralPoints_1.AllDegrees_1
