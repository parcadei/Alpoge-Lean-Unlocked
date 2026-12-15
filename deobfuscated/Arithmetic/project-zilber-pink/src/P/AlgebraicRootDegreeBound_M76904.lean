import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.ProjectiveIdealOfChartGenerators_M54608
import P.EllipticRelationDescent_M47671

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial EllipticFunctionArithmetic AnalyticFieldExtensions_1 ContinuousDifferentiability_1 AnalyticFieldExtensions_1.Z.IntegralExtensions_1
open AnalyticFieldExtensions_1.Z (complex_tuple_rank_condition ValuativeRankOneBounds complexify_polynomials)

namespace AnalyticFieldExtensions_2.IntegralFieldExtension_2

noncomputable section

theorem algebraic_root_degree_bound {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have h_ne_zero_1206 : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', h_ne_zero_1206, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := EllipticFunctionArithmetic.C.WeierstrassPolynomials.finite_conjugates_of_integral_tuple K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') h_ne_zero_1206

theorem finite_point_estimate_of_uniform_bound {n : ℕ} (K0 : IntermediateField ℚ ℂ) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) K0))
    (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n) (ε h_arg_986 : ℝ)
    (h_loc_19122 : ∀ T' : ℝ, 1 ≤ T' → ∀ Adj_101 : Finset (Fin n → ℂ),
      (∀ z ∈ Adj_101, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          AnalyticFieldExtensions_1.mobius_family_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z) →
      h_arg_986 * T' ^ ε < (Adj_101.card : ℝ) → ∃ p ∈ Adj_101, complex_coordinate_matching (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions p)
    (frame_residual : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range frame_residual)))
    (h_loc_20222 : ValuativeRankOneBounds T FilteredCoefficientConditions a frame_residual) (h_le_3485 : ∀ F ∈ IndependentResidueFamily, MvPolynomial.aeval frame_residual F = 0)
    (padic_matrix_condition : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, EllipticFunctionArithmetic.complex_polynomial_relation (padic_matrix_condition i) (frame_residual (a i)) (frame_residual i)) (h_loc_5255 : ∀ i ∈ FilteredCoefficientConditions, 2 ≤ padic_matrix_condition i)
    (hNX : ∀ i, (padic_matrix_condition i : ℝ) ≤ X)
    (hineq : h_arg_986 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range frame_residual)) : ℝ)) :
    ∃ (σ : ℂ →ₐ[K0] ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) ∧ complex_coordinate_matching (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions p ∧
      AnalyticFieldExtensions_1.complex_coordinate_transform_1 p = fun i => σ (frame_residual i) := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range frame_residual) with h_loc_21268
  have h_mem_2201 : ∀ i, frame_residual i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let flatten_coordinates : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨frame_residual i, h_mem_2201 i⟩
  have ring_hom_ext_of_surjective_mod : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, flatten_coordinates ι = fun i => σ (frame_residual i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := EllipticFunctionArithmetic.C.elliptic_period_function_space_1.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨frame_residual i, h_mem_2201 i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => exists_fundamental_domain_preimage w
  choose homogeneous_frobenius_lift h_arg_10822 h_arg_14287 h_arg_7333 h_arg_6633 using hlift
  let shifted_cyclic_ratio : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => homogeneous_frobenius_lift (y i)
  have h_loc_6635 : ∀ y, AnalyticFieldExtensions_1.complex_coordinate_transform_1 (shifted_cyclic_ratio y) = y := fun y => funext fun i => h_arg_6633 (y i)
  let Adj_101 : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => shifted_cyclic_ratio (flatten_coordinates ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => shifted_cyclic_ratio (flatten_coordinates ι)) := by
    intro ι ι' h
    have h1 : flatten_coordinates ι = flatten_coordinates ι' := by
      have h2 := congrArg AnalyticFieldExtensions_1.complex_coordinate_transform_1 h
      simp only [h_loc_6635] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) h_loc_21268 ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (Adj_101.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have h_exists_91 : ∀ z ∈ Adj_101, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        AnalyticFieldExtensions_1.mobius_family_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := ring_hom_ext_of_surjective_mod ι
    have h_loc_13962 : ∀ i, EllipticFunctionArithmetic.complex_polynomial_relation (padic_matrix_condition i) (flatten_coordinates ι (a i)) (flatten_coordinates ι i) := by
      intro i
      rw [hσ]
      exact ((AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_bound_1 σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, EllipticFunctionArithmetic.J.satisfies_hypersurface_equations g ∧ g.det = (padic_matrix_condition i : ℤ) ∧
        EllipticFunctionArithmetic.mobius_relation g (shifted_cyclic_ratio (flatten_coordinates ι) (a i)) (shifted_cyclic_ratio (flatten_coordinates ι) i) := by
      intro i
      have h1 : EllipticFunctionArithmetic.complex_polynomial_relation (padic_matrix_condition i) (EllipticFunctionArithmetic.complex_differential_factor (shifted_cyclic_ratio (flatten_coordinates ι) (a i))) (EllipticFunctionArithmetic.complex_differential_factor (shifted_cyclic_ratio (flatten_coordinates ι) i)) := by
        rw [← complex_factor_eq_eisenstein_quotient (h_arg_10822 _), ← complex_factor_eq_eisenstein_quotient (h_arg_10822 _)]
        show EllipticFunctionArithmetic.complex_polynomial_relation (padic_matrix_condition i) (AnalyticFieldExtensions_1.complex_differential_factor (homogeneous_frobenius_lift (flatten_coordinates ι (a i)))) (AnalyticFieldExtensions_1.complex_differential_factor (homogeneous_frobenius_lift (flatten_coordinates ι i)))
        rw [h_arg_6633, h_arg_6633]
        exact h_loc_13962 i
      exact EllipticFunctionArithmetic.J.residue_linear_independence_criterion (padic_matrix_condition i) _ _ (h_arg_10822 _) (h_arg_10822 _) h1
    choose h_loc_384 h_loc_5630 h_mem_12 h_le_8841 using hg
    have h_loc_7508 : ∀ i, ((h_loc_384 i).map (Int.cast : ℤ → ℝ)).det = (padic_matrix_condition i : ℝ) := by
      intro i
      have h := h_mem_12 i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((h_loc_384 i 0 0 * h_loc_384 i 1 1 - h_loc_384 i 0 1 * h_loc_384 i 1 0 : ℤ)) : ℝ) = ((padic_matrix_condition i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((h_loc_384 i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * shifted_cyclic_ratio (flatten_coordinates ι) (a i) +
        ((((h_loc_384 i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        shifted_cyclic_ratio (flatten_coordinates ι) i * (((((h_loc_384 i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * shifted_cyclic_ratio (flatten_coordinates ι) (a i) +
          ((((h_loc_384 i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (h_le_8841 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (h_loc_384 i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨h_loc_384 i r s, rfl⟩, ?_⟩,
      ?_, fun i => ⟨h_arg_14287 _, h_arg_7333 _, h_arg_10822 _, ?_, heqR i, fun hi => ⟨h_loc_20222.2.1 i hi, ?_⟩⟩⟩
    · have hb := fundamental_domain_comparison ((h_loc_384 i).map (Int.cast : ℤ → ℝ)) (shifted_cyclic_ratio (flatten_coordinates ι) (a i)) (shifted_cyclic_ratio (flatten_coordinates ι) i)
        (fun r s => ⟨h_loc_384 i r s, rfl⟩) (by rw [h_loc_7508]; exact_mod_cast (by
          have := (h_le_8841 i).1; rw [h_mem_12 i] at this; exact_mod_cast this))
        (h_arg_14287 _) (sqrt_three_div_two_le_im (h_arg_10822 _) (h_arg_14287 _) (h_arg_7333 _)) (h_arg_14287 _)
        (sqrt_three_div_two_le_im (h_arg_10822 _) (h_arg_14287 _) (h_arg_7333 _)) (heqR i) r s
      rw [h_loc_7508] at hb
      have lie_103 : (0 : ℝ) ≤ padic_matrix_condition i := Nat.cast_nonneg _
      have hsq : (padic_matrix_condition i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ lie_103 (hNX i) 2
      linarith
    · exact complexified_polynomial_relation IndependentResidueFamily _ (by
        rw [h_loc_6635, hσ]
        intro F hF
        rw [aeval_alg_hom, h_le_3485 F hF, map_zero])
    · rw [h_loc_7508]
      have := (h_le_8841 i).1
      rw [h_mem_12 i] at this
      exact_mod_cast this
    · have hai := h_loc_20222.2.1 i hi
      have hM := h_le_8841 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (h_loc_384 i).det := by rw [h_mem_12 i]; exact_mod_cast h_loc_5255 i hi
      have := mobius_fixed_lower_left_ne_zero (h_loc_384 i) (shifted_cyclic_ratio (flatten_coordinates ι) i) (h_arg_10822 _) (h_loc_5630 i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have pol_110 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : h_arg_986 * (10 * X ^ 2) ^ ε < (Adj_101.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨p, hp, hacc⟩ := h_loc_19122 _ pol_110 Adj_101 h_exists_91 hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hp
  obtain ⟨σ, hσ⟩ := ring_hom_ext_of_surjective_mod ι
  refine ⟨σ, p, fun i => ?_, hacc, ?_⟩
  · rw [← hι]; exact h_arg_10822 _
  · rw [← hι, h_loc_6635, hσ]

theorem rpow_square_pow_le_two_mul_sqrt (M : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hM : 0 ≤ M) :
    (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 2 * Real.sqrt M := by
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h_loc_8506 : (κ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e1 : (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) =
      (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) * Real.sqrt M := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← pow_mul, ← Real.rpow_natCast M (κ * 2),
      ← Real.rpow_mul hM, Real.sqrt_eq_rpow,
      show ((κ * 2 : ℕ) : ℝ) * (1 / ((4 * κ : ℕ) : ℝ)) = 1 / 2 by push_cast; field_simp; ring]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 10 ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith))
    _ ≤ 16 ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem scaled_rpow_lt_of_sq_lt (A D c d : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hA : 1 ≤ A) (hD : 1 ≤ D) (hc : 0 ≤ c)
    (hd : 8 * A * D * c ^ 2 < d) :
    c * (10 * ((2 * A * (D * d)) ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) < d := by
  have h_loc_9582 : 0 ≤ 8 * A * D * c ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg c)
  have has_matrix_derivative_at_ratio : 0 < d := lt_of_le_of_lt h_loc_9582 hd
  have hM : 0 ≤ 2 * A * (D * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg (by linarith) has_matrix_derivative_at_ratio.le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (rpow_square_pow_le_two_mul_sqrt _ κ hκ hM) hc) ?_
  have hs := Real.sq_sqrt hM
  have h2 : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 < d ^ 2 := by
    have e : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 = 4 * c ^ 2 * (2 * A * (D * d)) := by
      rw [mul_pow, mul_pow, hs]; ring
    rw [e]; nlinarith [mul_lt_mul_of_pos_right hd has_matrix_derivative_at_ratio]
  exact lt_of_pow_lt_pow_left₀ 2 has_matrix_derivative_at_ratio.le h2

theorem zilber_pink_height_of_derivative (h_arg_7991 : ContinuousDifferentiability_1.bounded_complex_self_relation) : projective_image_homogenization_principle := by
  intro A B ν n δ D r K x IndependentResidueFamily hH hFG hδ halg commuting_matrix_polynomial_relation hrn h_le_3485
  classical
  obtain ⟨definable_coordinate_bounds, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have mem_iff_height_zero : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  obtain ⟨⟨T, FilteredCoefficientConditions, a⟩, h_loc_16453, h_loc_20222⟩ := exists_bounded_rank_data x r commuting_matrix_polynomial_relation
  have h_loc_8922 : T.card ≤ r := h_loc_16453
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      obtain ⟨i, rfl⟩ := hy; exact (halg i).isIntegral
  have exists_normalized_moment_derivative : 0 < Module.finrank K (IntermediateField.adjoin K (Set.range x)) := Module.finrank_pos
  have hD1 : 0 < D := lt_of_lt_of_le Module.finrank_pos hrank
  set d := Module.finrank K (IntermediateField.adjoin K (Set.range x)) with hd
  have exists_weighted_homogeneous_monic_relation : ∀ i, IsAlgebraic (EllipticFunctionArithmetic.C.NoetherianSetSystem t) (x i) ∧ (minpoly (EllipticFunctionArithmetic.C.NoetherianSetSystem t) (x i)).natDegree ≤ D * d := by
    intro i
    have hxi : x i ∈ IntermediateField.adjoin K (Set.range x) :=
      IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    have hint : IsIntegral K (x i) := (halg i).isIntegral
    obtain ⟨h1, h2⟩ := algebraic_root_degree_bound K₀ (x i) ((minpoly K (x i)).map (algebraMap K ℂ))
      (Polynomial.map_ne_zero (minpoly.ne_zero hint))
      (fun j => by rw [Polynomial.coeff_map]; exact mem_iff_height_zero _ ((minpoly K (x i)).coeff j).2)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval K (x i))
    refine ⟨h1, h2.trans (Nat.mul_le_mul hrank ?_)⟩
    have e : minpoly K (x i) =
        minpoly K (⟨x i, hxi⟩ : IntermediateField.adjoin K (Set.range x)) :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K (Set.range x)) ℂ).injective ⟨x i, hxi⟩
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective, e]
    haveI : Module.Free K (IntermediateField.adjoin K (Set.range x)) := Module.Free.of_divisionRing _ _
    exact minpoly.natDegree_le _
  have hL := h_arg_7991 (A : ℝ) B (by exact_mod_cast hH.one) hH.abc definable_coordinate_bounds t ht (D * d)
  have h_loc_20991 := h_loc_20222
  obtain ⟨h_arg_2903, h_arg_4698, -, hoff⟩ := h_loc_20991
  have hN : ∀ i, ∃ N : ℕ, EllipticFunctionArithmetic.complex_polynomial_relation N (x (a i)) (x i) ∧ (i ∈ FilteredCoefficientConditions → 2 ≤ N) ∧
      (N : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ exists_integral_lift_of_integer B := by
    intro i
    by_cases hi : i ∈ FilteredCoefficientConditions
    · have hai : a i = i := h_arg_4698 i hi
      obtain ⟨N, hN2, h_le_2509, h_loc_4948⟩ := (hL.2 (x i) (exists_weighted_homogeneous_monic_relation i).1 (exists_weighted_homogeneous_monic_relation i).2 ((h_arg_2903 i).1 hi)).2
      exact ⟨N, by rw [hai]; exact h_loc_4948, fun _ => hN2, h_le_2509⟩
    · obtain ⟨-, hac, N, log_size_le⟩ := hoff i hi
      have h_loc_16230 : ¬ EllipticFunctionArithmetic.IsCM_1 (x (a i)) := fun h => hac ((h_arg_2903 (a i)).2 h)
      exact ⟨N, log_size_le, fun h => absurd h hi,
        hL.1 _ _ N (exists_weighted_homogeneous_monic_relation (a i)).1 (exists_weighted_homogeneous_monic_relation i).1 (exists_weighted_homogeneous_monic_relation (a i)).2 (exists_weighted_homogeneous_monic_relation i).2 h_loc_16230 log_size_le⟩
  choose padic_matrix_condition h_arg_11739 h_arg_13194 h_arg_7011 using hN
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hH.one
  have h_loc_7992 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have val_151 : 1 ≤ exists_integral_lift_of_integer B := Nat.one_le_iff_ne_zero.2 (by unfold ContinuousDifferentiability_1.exists_integral_lift_of_integer; positivity)
  have h_le_2598 : (1 : ℝ) ≤ ((D * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hM1 : (1 : ℝ) ≤ 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) := by nlinarith
  by_cases h_loc_18716 : (d : ℝ) ≤ 8 * (A : ℝ) * (D : ℝ) * ((ν δ : ℕ) : ℝ) ^ 2
  · left
    refine ⟨a i0, i0, padic_matrix_condition i0, ?_, h_arg_11739 i0, fun h => ?_⟩
    · have h1 : 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) ≤ (((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h_loc_18716
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith) : (0 : ℝ) ≤ 2 * A * D)
        push_cast; nlinarith [this]
      have h2 : (padic_matrix_condition i0 : ℝ) ≤ (((4 * A * D * ν δ) ^ (2 * exists_integral_lift_of_integer B) : ℕ) : ℝ) := by
        calc (padic_matrix_condition i0 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ exists_integral_lift_of_integer B := h_arg_7011 i0
          _ ≤ ((((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2) ^ exists_integral_lift_of_integer B := pow_le_pow_left₀ (by linarith) h1 _
          _ = (((4 * A * D * ν δ) ^ (2 * exists_integral_lift_of_integer B) : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; ring
      exact_mod_cast h2
    · by_cases hi : i0 ∈ FilteredCoefficientConditions
      · exact h_arg_13194 i0 hi
      · exact absurd (by rw [← h]; exact (hoff i0 hi).1) mul_vec_mem_kernel
  · right
    push_neg at h_loc_18716
    have h_le_5652 : ∀ G ∈ complexify_polynomials IndependentResidueFamily, G.totalDegree ≤ δ := by
      intro G hG
      simp only [AnalyticFieldExtensions_1.Z.complexify_polynomials, Finset.mem_image] at hG
      obtain ⟨period_function_space, hne_106, rfl⟩ := hG
      have h1 : (MvPolynomial.map (algebraMap K ℂ) period_function_space).totalDegree ≤ period_function_space.totalDegree := by
        simp only [MvPolynomial.totalDegree]
        exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
      exact h1.trans (h_le_3485 period_function_space hne_106).1
    have h_loc_19122 : ∀ T' : ℝ, 1 ≤ T' → ∀ Adj_101 : Finset (Fin n → ℂ),
        (∀ z ∈ Adj_101, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
            AnalyticFieldExtensions_1.mobius_family_condition (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions g z) →
        (ν δ : ℝ) * T' ^ ((1 : ℝ) / ((4 * exists_integral_lift_of_integer B : ℕ) : ℝ)) < (Adj_101.card : ℝ) →
          ∃ p ∈ Adj_101, complex_coordinate_matching (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions p :=
      fun T' hT' Adj_101 h_mem_2392 hlt => hH.exists_uniform_valuation_bound_of_is_algebraic n le_rfl δ (complexify_polynomials IndependentResidueFamily) a FilteredCoefficientConditions T' Adj_101 h_le_5652 hT' h_mem_2392 hlt
    have hX : (1 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ exists_integral_lift_of_integer B := one_le_pow₀ hM1
    have hineq : (ν δ : ℝ) * (10 * ((2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ exists_integral_lift_of_integer B) ^ 2) ^
        ((1 : ℝ) / ((4 * exists_integral_lift_of_integer B : ℕ) : ℝ)) < (d : ℝ) := by
      have := scaled_rpow_lt_of_sq_lt (A : ℝ) (D : ℝ) (ν δ : ℝ) (d : ℝ) (exists_integral_lift_of_integer B) val_151 hA1 h_loc_7992 (Nat.cast_nonneg _) h_loc_18716
      rw [Nat.cast_mul]; exact this
    obtain ⟨σ, p, h_arg_12947, hacc, h_le_639⟩ := finite_point_estimate_of_uniform_bound K IndependentResidueFamily T FilteredCoefficientConditions a _ _ h_loc_19122 x hfd h_loc_20222
      (fun F hF => (h_le_3485 F hF).2) padic_matrix_condition _ hX h_arg_11739 h_arg_13194 h_arg_7011 hineq
    exact ⟨σ, T, FilteredCoefficientConditions, a, p, h_loc_8922, h_loc_20222, h_arg_12947, hacc, h_le_639⟩

end

end AnalyticFieldExtensions_2.IntegralFieldExtension_2

namespace AnalyticFieldExtensions_2

theorem height_bound_of_polynomial_derivatives : ContinuousDifferentiability_1.mobius_matrix_entry_bound → ContinuousDifferentiability_1.bounded_complex_self_relation → projective_image_homogenization_principle := fun _ h => AnalyticFieldExtensions_2.IntegralFieldExtension_2.zilber_pink_height_of_derivative h

end AnalyticFieldExtensions_2
