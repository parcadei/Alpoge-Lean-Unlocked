import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace absolute_value_bound

theorem derivative_const_add_var {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, algebra_map_eq_single_zero_3]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def restrict_derivation_to_int {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (padic_field_derivation : Derivation F L M) : Derivation ℤ L M where
  toFun := padic_field_derivation
  map_add' := padic_field_derivation.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (padic_field_derivation x)
    exact (map_zsmul padic_field_derivation n x).trans h1.symm
  map_one_eq_zero' := padic_field_derivation.map_one_eq_zero
  leibniz' := padic_field_derivation.leibniz

theorem restrict_padic_derivation_apply {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (padic_field_derivation : Derivation F L M) (f : L) :
    restrict_derivation_to_int padic_field_derivation f = padic_field_derivation f := rfl

theorem order_and_coeff_mul {F : Type} [Field F] {Y W : F⸨X⸩} {b c : F} (hY : Y.order = 0)
    (hb : Y.coeff 0 = b) (analytic_polynomial_condition_of_special_linear : b ≠ 0) (hW : W.order = 0) (hc : W.coeff 0 = c) (hc0 : c ≠ 0) :
    (Y * W).order = 0 ∧ (Y * W).coeff 0 = b * c := by
  have h_mem_1528 : Y ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hb; exact analytic_polynomial_condition_of_special_linear hb.symm
  have h_ne_zero_699 : W ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hc; exact hc0 hc.symm
  refine ⟨by rw [HahnSeries.order_mul h_mem_1528 h_ne_zero_699, hY, hW, add_zero], ?_⟩
  have := HahnSeries.coeff_mul_order_add_order Y W
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hY, hW, add_zero] at this
  rw [this, hb, hc]

theorem coeff_zero_const_div {F : Type} [Field F] (c : F) {Z : F⸨X⸩} {z : F} (int_109 : Z.order = 0)
    (hz : Z.coeff 0 = z) (h_loc_8439 : z ≠ 0) : (algebraMap F F⸨X⸩ c / Z).coeff 0 = c / z := by
  have h_diff : Z ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hz; exact h_loc_8439 hz.symm
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hC : algebraMap F F⸨X⸩ c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have h_loc_19606 : algebraMap F F⸨X⸩ c / Z * Z = algebraMap F F⸨X⸩ c := div_mul_cancel₀ _ h_diff
  have tan_101 : algebraMap F F⸨X⸩ c / Z ≠ 0 := div_ne_zero hC h_diff
  have h_loc_11950 : (algebraMap F F⸨X⸩ c / Z).order = 0 := by
    have h1 := HahnSeries.order_mul tan_101 h_diff
    rw [h_loc_19606, int_109, add_zero, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at h1
    rw [LaurentSeries.algebraMap_apply]
    exact h1.symm
  have h2 := HahnSeries.coeff_mul_order_add_order (algebraMap F F⸨X⸩ c / Z) Z
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_loc_11950, int_109, hz, add_zero, h_loc_19606] at h2
  have h3 : (algebraMap F F⸨X⸩ c).coeff 0 = c := by simp [LaurentSeries.algebraMap_apply]
  rw [h3] at h2
  rw [eq_div_iff h_loc_8439, ← h2]

theorem laurent_approximation_const_mul {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} {θ : F⸨X⸩} (c : F)
    (h : laurent_approximation 1 A θ) : laurent_approximation 1 A (algebraMap F F⸨X⸩ c * θ) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      h.1 n hn, smul_zero]
  · have := Submodule.smul_mem _ (algebraMap F A c) h.2
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem non_102 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (z : ℤ) :
    v (z : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v]
  have := FinitePlace.norm_le_one F v.maximalIdeal (z : 𝓞 F)
  simpa using this

theorem exists_period_endomorphism {m1 dot_product_singleton_words : ℝ≥0∞} (h1 : m1 < ⊤) (h2 : dot_product_singleton_words < ⊤) :
    ∃ s : ℕ, 0 < s ∧ 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m1) ≤ 1 ∧
      16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * dot_product_singleton_words) ≤ 1 := by
  have t : ∀ m : ℝ≥0∞, m < ⊤ → ∀ᶠ s : ℕ in atTop, 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m) ≤ 1 := by
    intro m hm
    have h0 : Tendsto (fun s : ℕ => ((s ^ 2 : ℕ) : ℝ≥0∞)⁻¹) atTop (nhds 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h3 : Tendsto (fun s : ℕ => 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m)) atTop (nhds 0) := by
      have := ENNReal.Tendsto.const_mul (a := 16) (ENNReal.Tendsto.mul_const h0 (Or.inr hm.ne))
        (Or.inr ENNReal.ofNat_ne_top)
      simp only [zero_mul, mul_zero] at this
      refine this.congr fun s => ?_
      simp [Nat.cast_pow, ENNReal.inv_pow]
    exact (h3.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  obtain ⟨s, ⟨hs1, det_eq_weight_two_minor⟩, hs0⟩ := (((t m1 h1).and (t dot_product_singleton_words h2)).and (eventually_gt_atTop 0)).exists
  exact ⟨s, hs0, hs1, det_eq_weight_two_minor⟩

theorem laurent_derivation_compatibility {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (loc : comparison_map_specialization_condition) (g : ℕ) (j : K →ₐ[F] F⸨X⸩) (hgen : rational_bivariate_degree_condition F K g)
    (ht : ∃ t, (j t).order = 1) (padic_field_derivation : Derivation F F⸨X⸩ F⸨X⸩)
    (hD0 : ∀ f, padic_field_derivation f = LaurentSeries.derivative F f) (s : Set K) (f x : K) (hx : padic_field_derivation (j x) = 1)
    (h : ∀ (M : Type) [AddCommGroup M] [Module K M] (D : Derivation ℤ K M)
      (O : ValuationSubring K), polynomial_direction_condition_1 O D s (f • D x)) :
    laurent_approximation 1 (regular_away_from_pole_algebra j) (j f) := by
  let _ : Algebra K F⸨X⸩ := (j : K →+* F⸨X⸩).toAlgebra
  let D : Derivation ℤ K F⸨X⸩ :=
    { toFun := fun u => padic_field_derivation (j u)
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun n u => by
        simp only [RingHom.id_apply]
        rw [map_zsmul j n u, map_zsmul padic_field_derivation n (j u)]
      map_one_eq_zero' := by
        show padic_field_derivation (j 1) = 0
        rw [map_one]
        exact padic_field_derivation.map_one_eq_zero
      leibniz' := fun a b => by
        show padic_field_derivation (j (a * b)) = a • padic_field_derivation (j b) + b • padic_field_derivation (j a)
        rw [map_mul, padic_field_derivation.leibniz]
        rfl }
  have hD : ∀ u, D u = padic_field_derivation (j u) := fun u => rfl
  refine loc F K g j hgen ht (j f) fun O _ => ?_
  have hm := h F⸨X⸩ D O
  have e : f • D x = j f := by
    rw [hD, hx, Algebra.smul_def, mul_one]
    rfl
  rw [polynomial_direction_condition_1, e] at hm
  refine AddSubgroup.closure_mono ?_ hm
  rintro m ⟨a, ha, u, hu, -, rfl⟩
  refine ⟨a, ha, u, hu, ?_⟩
  rw [Algebra.smul_def, hD, hD0]
  rfl

theorem aeval_map_int_cast_rat {A B : Type} [Ring A] [Ring B] (f : A →+* B) (x : A) (p : ℤ[X]) :
    f (aeval x p) = aeval (f x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

end absolute_value_bound

theorem absolute_value_growth_condition_9 : absolute_value_bound_condition_21 := by
  intro field_data loc map_eval_two_eq_projection h_arg_4562 law two field_bound_of_polynomial_condition h_arg_6271 h_arg_10295 n r α β B hn hFH
  obtain ⟨N, hN, transformed_vector_eigenvalue⟩ := h_arg_10295 n hn
  obtain ⟨R, hR, commuting_matrix_polynomial_relation⟩ := h_arg_6271 n hn
  obtain ⟨N', hN', hsep⟩ := field_bound_of_polynomial_condition n hn
  have h_loc_24843 := (hsep ℂ (by exact_mod_cast hN')).2
  rw [Polynomial.map_mul] at h_loc_24843
  have h_loc_20403 := h_loc_24843.of_mul_left
  have h_loc_18111 : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)).natDegree = 3 := by
    have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)) = X ^ 3 - C 2 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      rw [← map_ofNat C 2]
    rw [this, Polynomial.natDegree_X_pow_sub_C]
  have hm1 := law.2 _ h_loc_20403 h_loc_18111.ge
  have par_101 := law.2 _ h_loc_24843 (by
    rw [Polynomial.natDegree_mul h_loc_20403.ne_zero h_loc_24843.of_mul_right.ne_zero]
    omega)
  obtain ⟨s, hs0, hs1, det_eq_weight_two_minor⟩ := absolute_value_bound.exists_period_endomorphism hm1 par_101
  set M : ℤ := N * (small (n + 1) : ℤ) with h_arg_5284
  have hM : M ≠ 0 := mul_ne_zero hN (by exact_mod_cast (Nat.factorial_pos _).ne')
  refine ⟨|α| * r * Real.log |(M : ℝ)| + B + r * Real.log R + r * Real.log s, ?_⟩
  intro F _ _ a b c hr hb hc hab hac
  obtain ⟨K, _, _, x, y, w, j, hy2, exists_norm_reduction, h_loc_10244, h_loc_11716, h_arg_9592, hgen, h_loc_10644⟩ :=
    transformed_vector_eigenvalue F a b c hb hc hab hac
  obtain ⟨S, hS, hS0, hS1⟩ := field_data.tuple_prime_support F M hM
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, h_loc_10244.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, h_loc_19016⟩ := field_data.exists_filtered_section_of_degree_zero F K (n + 1) j (Nat.succ_pos n) hgen ht
  have h_loc_15525 : ∀ v ∉ S, GoodReduction_1 (n + 1) (regular_away_from_pole_algebra j) v.1 := by
    intro v wed_100
    have h1 := hS v wed_100
    have hN1 := absolute_value_bound.non_102 v N
    have hs1 := absolute_value_bound.non_102 v (small (n + 1) : ℤ)
    rw [h_arg_5284, Int.cast_mul, map_mul] at h1
    have lie_103 : 0 ≤ v N := apply_nonneg _ _
    have hs0 : 0 ≤ v ((small (n + 1) : ℤ) : F) := apply_nonneg _ _
    have e1 : v (N : F) = 1 := by nlinarith
    have e2 : v ((small (n + 1) : ℤ) : F) = 1 := by nlinarith
    exact h_loc_19016 v (by exact_mod_cast e2) (h_loc_10644 v e1)
  have hle := hFH F F hr (regular_away_from_pole_algebra j) S hpc h_loc_15525 1 one_pos
  simp only [Module.finrank_self, Nat.cast_one, one_mul] at hle
  obtain ⟨padic_field_derivation, hD0⟩ := field_data.leibniz F
  have hne_103 : padic_field_derivation (j x) = 1 := by rw [hD0, h_loc_10244.1, absolute_value_bound.derivative_const_add_var]
  have hyw := absolute_value_bound.order_and_coeff_mul h_loc_10244.2.1 h_loc_10244.2.2.1 h_loc_10244.2.2.2 h_loc_11716.2.1 h_loc_11716.2.2.1 h_loc_11716.2.2.2
  have h_mem_1528 : j y ≠ 0 := by
    intro h0
    have := h_loc_10244.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have h_ne_zero_699 : j w ≠ 0 := by
    intro h0
    have := h_loc_11716.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hc this.symm
  have h_loc_14592 : j y ^ 2 = j x ^ 3 - 2 := by rw [← map_pow, hy2, map_sub, map_pow, map_ofNat]
  have h_ne_zero_440 : y * w ≠ 0 := by
    intro h0
    apply mul_ne_zero h_mem_1528 h_ne_zero_699
    rw [← map_mul, h0, map_zero]
  have combine_arithmetic_bounds : ∀ f : K, j f ∈ Subfield.closure (regular_away_from_pole_algebra j : Set F⸨X⸩) := by
    intro f
    obtain ⟨e, he0, he, hef⟩ := (field_data.card_mul_error_le F K (n + 1) j hgen ht).2.2 f
    have h1 : j e ∈ regular_away_from_pole_algebra j := Algebra.subset_adjoin ⟨e, he, rfl⟩
    have h2 : j (e * f) ∈ regular_away_from_pole_algebra j := Algebra.subset_adjoin ⟨e * f, hef, rfl⟩
    have h_le_7686 : j e ≠ 0 := (_root_.map_ne_zero j).mpr he0
    have : j f = j (e * f) / j e := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have nonvanishing_on_closed_ball_of_frequently : Subfield.closure {j x, j y, j w} ≤ Subfield.closure (regular_away_from_pole_algebra j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    exacts [combine_arithmetic_bounds x, combine_arithmetic_bounds y, combine_arithmetic_bounds w]
  set θ := j ((R : K) / (y * w)) with hθ
  set θ' := j ((R : K) / y) with h_loc_10794
  have h_loc_23201 : θ = (R : F⸨X⸩) / (j y * j w) := by rw [hθ, map_div₀, map_natCast, map_mul]
  have h_loc_2001 : θ' = (R : F⸨X⸩) / j y := by rw [h_loc_10794, map_div₀, map_natCast]
  have h_ne_zero_1249 : θ.coeff 0 = R / (b * c) := by
    rw [h_loc_23201, ← map_natCast (algebraMap F F⸨X⸩) R]
    exact absolute_value_bound.coeff_zero_const_div _ hyw.1 hyw.2 (mul_ne_zero hb hc)
  have h_loc_3313 : θ'.coeff 0 = R * c / (b * c) := by
    rw [h_loc_2001, ← map_natCast (algebraMap F F⸨X⸩) R,
      absolute_value_bound.coeff_zero_const_div _ h_loc_10244.2.1 h_loc_10244.2.2.1 h_loc_10244.2.2.2]
    field_simp
  have h_loc_22429 : laurent_approximation 1 (regular_away_from_pole_algebra j) θ :=
    absolute_value_bound.laurent_derivation_compatibility loc (n + 1) j hgen ht padic_field_derivation hD0 {x, y, w} _ x hne_103
      fun M _ _ D O => (commuting_matrix_polynomial_relation K M D O x y w h_ne_zero_440 hy2 exists_norm_reduction).2
  have h_loc_8006 : laurent_approximation 1 (regular_away_from_pole_algebra j) θ' :=
    absolute_value_bound.laurent_derivation_compatibility loc (n + 1) j hgen ht padic_field_derivation hD0 {x, y, w} _ x hne_103
      fun M _ _ D O => (commuting_matrix_polynomial_relation K M D O x y w h_ne_zero_440 hy2 exists_norm_reduction).1
  have hint : ∀ v : FinitePlace F, series_approximation_condition 1 (regular_away_from_pole_algebra j) θ v.1 ∧
      series_approximation_condition 1 (regular_away_from_pole_algebra j) θ' v.1 := by
    intro v
    have hs' := fun O => commuting_matrix_polynomial_relation F⸨X⸩ F⸨X⸩ (absolute_value_bound.restrict_derivation_to_int padic_field_derivation) O (j x) (j y) (j w)
      (mul_ne_zero h_mem_1528 h_ne_zero_699) h_loc_14592 (by
        rw [← map_pow, exists_norm_reduction]
        exact absolute_value_bound.aeval_map_int_cast_rat (j : K →+* F⸨X⸩) x (homogeneous_pullback_comparison n))
    refine ⟨fun O _ => ?_, fun O _ => ?_⟩
    · obtain ⟨u, hu, com_102⟩ := map_eval_two_eq_projection F⸨X⸩ (absolute_value_bound.restrict_derivation_to_int padic_field_derivation) O _ _ (hs' O).2
      refine ⟨u, nonvanishing_on_closed_ball_of_frequently hu, ?_⟩
      rw [absolute_value_bound.restrict_padic_derivation_apply, absolute_value_bound.restrict_padic_derivation_apply, hne_103, smul_eq_mul, mul_one,
        hD0] at com_102
      rw [pow_one, h_loc_23201]
      exact com_102
    · obtain ⟨u, hu, com_102⟩ := map_eval_two_eq_projection F⸨X⸩ (absolute_value_bound.restrict_derivation_to_int padic_field_derivation) O _ _ (hs' O).1
      refine ⟨u, nonvanishing_on_closed_ball_of_frequently hu, ?_⟩
      rw [absolute_value_bound.restrict_padic_derivation_apply, absolute_value_bound.restrict_padic_derivation_apply, hne_103, smul_eq_mul, mul_one,
        hD0] at com_102
      rw [pow_one, h_loc_2001]
      exact com_102
  set k : F := (s : F)⁻¹ with hk
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0.ne'
  have h_loc_21359 : (R : F) ≠ 0 := by exact_mod_cast hR
  have h_le_3251 : (R : F⸨X⸩) ≠ 0 := by
    rw [← map_natCast (algebraMap F F⸨X⸩)]
    exact (_root_.map_ne_zero _).2 h_loc_21359
  have continuous_matrix_eq : y ^ 2 = aeval x ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F)) := by
    rw [hy2, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_sub, map_pow,
      Polynomial.aeval_X, map_ofNat]
  have differential_eq : (y * w) ^ 2 = aeval x (((X ^ 3 - 2) * homogeneous_pullback_comparison n : ℤ[X]).map (Int.castRingHom F)) := by
    rw [mul_pow, hy2, exists_norm_reduction, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_mul, map_sub,
      map_pow, Polynomial.aeval_X, map_ofNat]
  have h_loc_1088 : point_coordinate_condition j x (y * w) a (b * c) :=
    ⟨h_loc_10244.1, by rw [map_mul]; exact hyw.1, by rw [map_mul]; exact hyw.2, mul_ne_zero hb hc⟩
  have hj1 : j (aeval x (C k) / y) = algebraMap F F⸨X⸩ (k / R) * θ' := by
    rw [h_loc_2001, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast]
    field_simp
  have hj2 : j (aeval x (C k) / (y * w)) = algebraMap F F⸨X⸩ (k / R) * θ := by
    rw [h_loc_23201, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast, map_mul]
    field_simp
  have h_le_3447 : (j (aeval x (C k) / y)).coeff 0 = k / b := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes]
    exact absolute_value_bound.coeff_zero_const_div k h_loc_10244.2.1 h_loc_10244.2.2.1 hb
  have h_loc_13417 : (j (aeval x (C k) / (y * w))).coeff 0 = k / (b * c) := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_mul]
    exact absolute_value_bound.coeff_zero_const_div k hyw.1 hyw.2 (mul_ne_zero hb hc)
  let η : InfinitePlace F → F⸨X⸩ := fun v =>
    if 1 ≤ v c then j (aeval x (C k) / y) else j (aeval x (C k) / (y * w))
  have hη : ∀ v, laurent_approximation 1 (regular_away_from_pole_algebra j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → laurent_embedding_condition_1 1 (regular_away_from_pole_algebra j) (η v) σ := by
    intro v
    by_cases wed_100 : 1 ≤ v c
    · simp only [η, wed_100, ↓reduceIte]
      refine ⟨by rw [hj1]; exact absolute_value_bound.laurent_approximation_const_mul _ h_loc_8006,
        by rw [h_le_3447]; exact div_ne_zero (inv_ne_zero hsF) hb, fun σ _ => ?_⟩
      refine h_arg_4562 F K (n + 1) _ (C k) x y a b j σ hgen h_loc_10244 continuous_matrix_eq ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have smo_100 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [h_arg_9592, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', smo_100]
      convert hs1 using 2
      norm_num
    · simp only [η, wed_100, ↓reduceIte]
      refine ⟨by rw [hj2]; exact absolute_value_bound.laurent_approximation_const_mul _ h_loc_22429,
        by rw [h_loc_13417]; exact div_ne_zero (inv_ne_zero hsF) (mul_ne_zero hb hc), fun σ _ => ?_⟩
      refine h_arg_4562 F K (n + 1) _ (C k) x (y * w) a (b * c) j σ hgen h_loc_1088 differential_eq ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have smo_100 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [h_arg_9592, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', smo_100, Polynomial.map_mul]
      convert det_eq_weight_two_minor using 2
      norm_num
  have key := two F (regular_away_from_pole_algebra j) η θ θ' (b * c) c R _ (mul_ne_zero hb hc) hR hη h_loc_22429 h_loc_8006
    h_ne_zero_1249 h_loc_3313 (fun v => ⟨fun _ => (hint v).1, (hint v).2⟩) hle
  have h_lt_54 : (0 : ℝ) < s := by exact_mod_cast hs0
  have h_loc_5629 : ∀ v : InfinitePlace F,
      Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c) = -Real.log s := by
    intro v
    have hvs : v (s : F) = s := InfinitePlace.map_natCast v s
    have hvc : 0 < v c := InfinitePlace.pos_iff.2 hc
    by_cases wed_100 : 1 ≤ v c
    · simp only [η, wed_100, ↓reduceIte]
      rw [h_le_3447, Real.posLog_eq_log (by rw [abs_of_pos hvc]; exact wed_100)]
      have : k / b * (b * c) = k * c := by field_simp
      rw [this, map_mul, hk, map_inv₀, hvs, Real.log_mul (inv_ne_zero h_lt_54.ne') hvc.ne',
        Real.log_inv]
      ring
    · simp only [η, wed_100, ↓reduceIte]
      rw [h_loc_13417, (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_pos hvc]; exact (not_le.1 wed_100).le)]
      have : k / (b * c) * (b * c) = k := by field_simp
      rw [this, hk, map_inv₀, hvs, Real.log_inv]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) *
      (Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c)) = -(finrank ℚ F * Real.log s) := by
    simp_rw [h_loc_5629]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  rw [hsum] at key
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_loc_16046 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  have hls : 0 ≤ Real.log s := Real.log_natCast_nonneg s
  have h_le_912 : 0 ≤ Real.log |(M : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM
  have h1 : α * finite_place_set_weight (S : Set (FinitePlace F)) ≤ |α| * r * Real.log |(M : ℝ)| := by
    calc α * finite_place_set_weight (S : Set (FinitePlace F))
        ≤ |α| * finite_place_set_weight (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ |α| * (r * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd h_le_912) (abs_nonneg α)
      _ = |α| * r * Real.log |(M : ℝ)| := by ring
  have h2 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd h_loc_16046
  have h3 : (finrank ℚ F : ℝ) * Real.log s ≤ r * Real.log s := mul_le_mul_of_nonneg_right hd hls
  linarith

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
