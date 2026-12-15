import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace lang_silverman_height_bound_1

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

theorem laurent_subalgebra_extension_self {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) :
    w_arith.PolynomialLinearAlgebra_1.exists_countable_compatible_extension A F = A := by
  have : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y; ext n; simp
  simp only [w_arith.PolynomialLinearAlgebra_1.exists_countable_compatible_extension, this, Set.image_id]
  exact Algebra.adjoin_eq _

theorem valuation_constant_lt_one {F : Type} [Field F] (w : AbsoluteValue F ℝ) (O : ValuationSubring F⸨X⸩)
    (hO : ∀ c, algebraMap F F⸨X⸩ c ∈ O ↔ w c ≤ 1) (a : F) (ha : w a < 1) :
    O.valuation (algebraMap F F⸨X⸩ a) < 1 := by
  refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO a).2 ha.le)) fun h1 => ?_
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  have hinv : algebraMap F F⸨X⸩ a⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ (w.pos ha0)] at h2
  linarith

end lang_silverman_height_bound_1

theorem number_field_valuation_condition_15 : number_field_valuation_bounds_2 := by
  intro h_arg_2445 exists_bounded_conjugate_fields homogeneous_system_of_integral_extension gen red generalized_eigenvector_mul analytic_germ_comparison_1 valuation_of_polynomial_conditions sum F _ _ e R G N a b p hN hR h_loc_20591 hb hab hp exh_100
  set G' := G.map (Int.castRingHom F) with hG'
  obtain ⟨K, _, _, x, y, h_loc_16081⟩ := exists_bounded_conjugate_fields F G'
  have hlo_168 : PointTransferHypotheses (e + 1) G' := h_loc_20591 F (by exact_mod_cast hN)
  have hgen : rational_bivariate_degree_condition F K (e + 1) := gen F K (e + 1) G' x y hlo_168 h_loc_16081
  have hb2 : b ^ 2 = G'.eval a := by
    rw [hab, Polynomial.aeval_def, hG', Polynomial.eval_map, algebraMap_int_eq]
  obtain ⟨j, hj⟩ := homogeneous_system_of_integral_extension F K G' x y hlo_168.1 hlo_168.2.1 (by rw [hlo_168.2.2.1]; omega) h_loc_16081 a b hb hb2
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, h_loc_10644⟩ := h_arg_2445.exists_filtered_section_of_degree_zero F K (e + 1) j (Nat.succ_pos e) hgen ht
  refine ⟨regular_away_from_pole_algebra j, hpc,
    fun w h_le_5601 hws => h_loc_10644 w hws (red F K (e + 1) G N x y w h_loc_20591 h_le_5601 h_loc_16081), fun h hle => ?_⟩
  rw [lang_silverman_height_bound_1.laurent_subalgebra_extension_self] at hle
  have combine_arithmetic_bounds : ∀ f : K, j f ∈ Subfield.closure (regular_away_from_pole_algebra j : Set F⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (h_arg_2445.card_mul_error_le F K (e + 1) j hgen ht).2.2 f
    have h1 : j c ∈ regular_away_from_pole_algebra j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ regular_away_from_pole_algebra j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have hjc : j c ≠ 0 := (map_ne_zero j).mpr hc0
    have : j f = j (c * f) / j c := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have nonvanishing_on_closed_ball_of_frequently : Subfield.closure {j x, j y} ≤ Subfield.closure (regular_away_from_pole_algebra j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [combine_arithmetic_bounds x, combine_arithmetic_bounds y]
  obtain ⟨padic_field_derivation, hD0⟩ := generalized_eigenvector_mul F
  have hne_103 : lang_silverman_height_bound_1.restrict_derivation_to_int padic_field_derivation (j x) = 1 := by
    rw [lang_silverman_height_bound_1.restrict_padic_derivation_apply, hD0, hj.1, lang_silverman_height_bound_1.derivative_const_add_var]
  have hY : j y ≠ 0 := by
    intro h0
    have := hj.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have h_le_5311 : j y ^ 2 = G.eval₂ (Int.castRingHom F⸨X⸩) (j x) := by
    rw [← map_pow, h_loc_16081.2.1, ← Polynomial.aeval_algHom_apply, hG', Polynomial.aeval_def,
      Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have h_loc_10512 : ∀ q : F[X], q.natDegree + 1 ≤ e + 1 →
      laurent_approximation 1 (regular_away_from_pole_algebra j) (j (aeval x q / y)) ∧
        (j (aeval x q / y)).coeff 0 = q.eval a / b :=
    fun q hq => analytic_germ_comparison_1 F K (e + 1) G' q x y a b j hlo_168 h_loc_16081 hgen hj hq
  let η : InfinitePlace F → F⸨X⸩ := fun v => j (aeval x (p v) / y)
  let h_finite_103 : FinitePlace F → F[X] := fun v => if v a < 1 then C (R : F) else C (R : F) * X ^ e
  let θ : FinitePlace F → F⸨X⸩ := fun v => j (aeval x (h_finite_103 v) / y)
  have hdi_100 : ∀ v, (h_finite_103 v).natDegree + 1 ≤ e + 1 := by
    intro v
    simp only [h_finite_103]
    split_ifs
    · simp
    · have := Polynomial.natDegree_C_mul_X_pow_le (R : F) e
      omega
  have h_ne_zero_1249 : ∀ v, (θ v).coeff 0 = R * (if v a < 1 then 1 else a ^ e) / b := by
    intro v
    rw [(h_loc_10512 _ (hdi_100 v)).2]
    simp only [h_finite_103]
    split_ifs <;> simp
  have hη : ∀ v, laurent_approximation 1 (regular_away_from_pole_algebra j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → laurent_embedding_condition_1 1 (regular_away_from_pole_algebra j) (η v) σ := by
    intro v
    obtain ⟨exists_weighted_homogeneous_monic_relation, eva_108, hm⟩ := hp v
    have hq : (p v).natDegree + 1 ≤ e + 1 := by omega
    obtain ⟨h1, h2⟩ := h_loc_10512 _ hq
    refine ⟨h1, by rw [h2]; exact div_ne_zero eva_108 hb, fun σ hσ => ?_⟩
    apply valuation_of_polynomial_conditions F K (e + 1) G' (p v) x y a b j hlo_168 h_loc_16081 hgen hj hq σ
    rw [hG', Polynomial.map_map, RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ)]
    exact hm σ hσ
  have hθ : ∀ v : FinitePlace F, laurent_approximation 1 (regular_away_from_pole_algebra j) (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧
      series_approximation_condition 1 (regular_away_from_pole_algebra j) (θ v) v.1 := by
    intro v
    refine ⟨(h_loc_10512 _ (hdi_100 v)).1, ?_, fun O hO => ?_⟩
    · rw [h_ne_zero_1249]
      have hR' : (R : F) ≠ 0 := by exact_mod_cast hR
      split_ifs with wed_100
      · simpa using div_ne_zero hR' hb
      · have ha : a ≠ 0 := by
          rintro rfl
          exact wed_100 (by simp)
        exact div_ne_zero (mul_ne_zero hR' (pow_ne_zero _ ha)) hb
    · obtain ⟨level_ne_one, exc_100⟩ := exh_100 F⸨X⸩ (lang_silverman_height_bound_1.restrict_derivation_to_int padic_field_derivation) O (j x) (j y) hY h_le_5311
      simp only [pow_one]
      by_cases wed_100 : v a < 1
      · obtain ⟨u, hu, com_102⟩ := exc_100 (lang_silverman_height_bound_1.valuation_constant_lt_one v.1 O hO a wed_100)
        refine ⟨u, nonvanishing_on_closed_ball_of_frequently hu, ?_⟩
        rw [hne_103, mul_one, lang_silverman_height_bound_1.restrict_padic_derivation_apply, hD0] at com_102
        convert com_102 using 2
        simp [θ, h_finite_103, wed_100]
      · obtain ⟨u, hu, com_102⟩ := level_ne_one
        refine ⟨u, nonvanishing_on_closed_ball_of_frequently hu, ?_⟩
        rw [hne_103, mul_one, lang_silverman_height_bound_1.restrict_padic_derivation_apply, hD0] at com_102
        convert com_102 using 2
        simp [θ, h_finite_103, wed_100]
  obtain ⟨hfin, hsum⟩ := sum F a b e R (fun v => (θ v).coeff 0) hb hR h_ne_zero_1249
  have key := hle η θ hη hθ hfin
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hq : (p v).natDegree + 1 ≤ e + 1 := by have := (hp v).1; omega
    rw [(h_loc_10512 _ hq).2, map_div₀, Real.log_div (InfinitePlace.pos_iff.2 (hp v).2.1).ne'
      (InfinitePlace.pos_iff.2 hb).ne']
  have e2 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v b) - e * log⁺ (v a)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e2]
  rw [e1] at key
  linarith

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
