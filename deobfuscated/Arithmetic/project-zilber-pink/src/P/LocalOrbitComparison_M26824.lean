import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.DifferentialHeightData_M91580

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix Complex MvPolynomial
open SiegelGeometry (HomogeneousEliminationData ThresholdIndexedPath complex_family_growth exists_uniform_residue_bound ex)
namespace local_approximation_bound
open finite_scale_index.L
variable {n : ℕ} {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ}

theorem estimate_add_pairing_le {ι κ : Type} [Finite ι] [Finite κ] (B : ℝ) : {v : ι → κ → ℤ | ∀ i j, |(v i j : ℝ)| ≤ B}.Finite :=
  (Set.Finite.pi' fun _ : ι => Set.Finite.pi' fun _ : κ => Set.finite_Icc (-⌈B⌉) ⌈B⌉).subset fun v h i j =>
    abs_le.1 (by exact_mod_cast (h i j).trans (Int.le_ceil B))
theorem mem_of_coordinate_closure {W : RootCorootAxioms n} (h : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ W) (a : complex_coordinate_condition n ℚ) : a ∈ W := by
  rw [pi_eq_sum_univ' a]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h (Pi.single i 1) using 1
  funext j; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply]
theorem find (separating_coordinates_smul : unlikely_intersection_height_bound) : F.multivariate_polynomial_hypothesis_2 := by
  intro D P c N c0
  obtain ⟨C, hC⟩ := separating_coordinates_smul D P c c0
  refine ((estimate_add_pairing_le (C * N ^ 2)).image fun v : transform_compatible D.n ℤ =>
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin).subset ?_
  rintro U ⟨d, y, r, o⟩
  obtain ⟨v, b, h⟩ := hC U y N r o d
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := mem_of_coordinate_closure (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← int_mul_vec_cast_rat]; exact (h a).1
  refine ⟨v, b, le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩⟩
  have z := eq_zero_of_residue_pairings o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := mem_of_coordinate_closure (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (scaled_mul_mem_filtration D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h a).2 w hw
        rw [int_mul_vec_cast_rat] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 d.1.ne')]

theorem analytic_bound_half_ball {Q : transform_compatible n ℝ} (h : Q.PosDef) (u v : complex_coordinate_condition n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, h.1.eq, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, s] at this
    linarith
  rw [discrim] at this; linarith
theorem quadratic_form_cauchy_schwarz (h : x ∈ D.X) (u v : complex_coordinate_condition D.n ℝ) :
    (u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v) ^ 2 ≤ (u ⬝ᵥ D.exists_exponential_summability x *ᵥ u) * (v ⬝ᵥ D.exists_exponential_summability x *ᵥ v) := by
  have := analytic_bound_half_ball (matrix_pos_def_of_mem h) u (affine_map_intertwines D.L x *ᵥ v)
  rwa [bilinear_form_eq_trace u (_ *ᵥ v), bilinear_form_eq_trace (_ *ᵥ v), mulVec_mulVec v (affine_map_intertwines D.L x), intertwiner_mul_self (mem_homogeneous_system h).1, one_mulVec, neg_sq,
    scaled_pairing_comm (_ *ᵥ v), ← bilinear_form_eq_trace v] at this
def projective_line_zero_count (a : complex_coordinate_condition n ℤ) : complex_coordinate_condition n ℝ := cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)
theorem cast_mul_vec (γ : matrix_transformation_group n) (a : complex_coordinate_condition n ℤ) : projective_line_zero_count (γ.1 *ᵥ a) = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ projective_line_zero_count a := by
  funext i; simp [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]
theorem exists_uniform_lattice_bound_1 (s2 : SiegelGeometry.paired_coordinate_locus_1) (P : matrix_transformation_group D.n) {c : ℝ} (c0 : 0 < c) {ν : ℝ} (n0 : 0 ≤ ν) : ∃ B : ℝ, ∀ x, D.CompatibleValuationFamily P c x →
    ∀ (ι : Type) (b : ι → complex_coordinate_condition D.n ℤ), (∀ l, projective_line_zero_count (b l) ⬝ᵥ D.exists_exponential_summability x *ᵥ projective_line_zero_count (b l) ≤ ν) →
      (∀ l, affine_map_intertwines D.L x *ᵥ projective_line_zero_count (b l) ∈ Submodule.span ℝ (Set.range fun l => projective_line_zero_count (b l))) →
        ∀ l j, |((P⁻¹.1 *ᵥ b l) j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  refine ⟨√(C * ν * ((ν + 1) / c)), ?_⟩
  rintro x ⟨hx, χ, w⟩ ι b hb st l j
  have e : exists_congruent_lift_of_small_coordinates ℝ P *ᵥ projective_line_zero_count (P⁻¹.1 *ᵥ b l) = projective_line_zero_count (b l) := by rw [cast_mul_vec, mulVec_mulVec, (lift_mul_inv_and_inv_mul P).1, one_mulVec]
  have q : ∀ u v, u ⬝ᵥ ((exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability x * exists_congruent_lift_of_small_coordinates ℝ P) *ᵥ v = (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ u) ⬝ᵥ D.exists_exponential_summability x *ᵥ exists_congruent_lift_of_small_coordinates ℝ P *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
  have := hC _ χ (projective_line_zero_count (P⁻¹.1 *ᵥ b l)) ((ν + 1) / c) ν w (by positivity) (by rw [q, e]; exact hb l) (fun i hi => by
    have s1 : projective_line_zero_count (Pi.single i 1 : complex_coordinate_condition D.n ℤ) = Pi.single i 1 := by
      funext j; simp only [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply]; split_ifs <;> simp
    refine ((one_mul _).symm.trans (single_dotProduct _ 1 i).symm).trans ?_
    rw [q, e, bilinear_form_eq_trace, neg_eq_zero]
    refine (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans ((Submodule.span_le (p := LinearMap.ker
      (Matrix.toLinearMap₂' ℝ (scaled_mul_mem_filtration D.L ℝ) (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ Pi.single i 1)))).2 ?_ (st l))
    rintro _ ⟨m, rfl⟩
    refine (Matrix.toLinearMap₂'_apply' _ _ _).trans ?_
    have a := quadratic_form_cauchy_schwarz hx (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ Pi.single i 1) (projective_line_zero_count (b m))
    have a1 : c * ((exists_congruent_lift_of_small_coordinates ℝ P *ᵥ Pi.single i 1) ⬝ᵥ D.exists_exponential_summability x *ᵥ exists_congruent_lift_of_small_coordinates ℝ P *ᵥ Pi.single i 1) ≤ χ i := by
      rw [← q]
      exact le_trans (mul_le_mul_of_nonneg_left (by simpa using le_abs_self _) c0.le) (w.2.2.1 i i)
    have a2 := (matrix_pos_def_of_mem hx).posSemidef.dotProduct_mulVec_nonneg (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ Pi.single i 1)
    rw [star_trivial] at a2
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (exists_congruent_lift_of_small_coordinates ℝ P *ᵥ Pi.single i 1) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ projective_line_zero_count (b m) = z :=
      ⟨(P.1 *ᵥ Pi.single i 1) ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ b m, by
        rw [← s1, ← cast_mul_vec]; simp [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, scaled_mul_mem_filtration, dotProduct, mulVec]⟩
    rw [hz] at a ⊢
    rw [div_mul_eq_mul_div, div_lt_one c0] at hi
    have a3 : (z : ℝ) ^ 2 < 1 := lt_of_mul_lt_mul_left (a := c) (by
      nlinarith [mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left (hb m) a2)) c0.le,
        mul_le_mul_of_nonneg_right a1 n0, w.2.1 i]) c0.le
    have le_one_sub_inv_mul : z ^ 2 < 1 := by exact_mod_cast a3
    exact_mod_cast (by nlinarith : z = 0)) j
  exact Real.abs_le_sqrt (by simpa [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using this)
theorem exists_residue_spanning_family (V : RootCorootAxioms n) : ∃ (s : ℕ) (z : Fin s → complex_coordinate_condition n ℤ), (∀ i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z i) ∈ V) ∧
    derivation_residue_set V ≤ Submodule.span ℝ (Set.range fun i => projective_line_zero_count (z i)) := by
  obtain ⟨s, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  choose d hd using fun i => IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (t i)
  choose z hz using hd
  have e : ∀ i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (z i) = ((d i : ℤ) : ℚ) • t i := fun i => funext fun j => by simpa [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using hz i j
  refine ⟨s, z, fun i => e i ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ha
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i => (r i : ℝ) / ((d i : ℤ) : ℝ), funext fun j => ?_⟩
  simp only [projective_line_zero_count, e, cartier_operator_of_perfect_field, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((d i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero (d i))
  field_simp
theorem adjoint_matrix_mul_vec {a z : complex_coordinate_condition D.n ℝ} (ha : a ∈ derivation_residue_set U) (hz : z ∈ derivation_residue_set (D.exists_common_valuation_denominator U)) : ad D.L ℝ a *ᵥ z = 0 := by
  rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
  refine map_mem_of_generators_mem (ad D.L ℝ z).mulVecLin ⊥ (fun b hb => ?_) ha
  rw [Submodule.mem_bot, mulVecLin_apply, ad_mul_vec_eq_neg_swap, neg_eq_zero]
  refine map_mem_of_generators_mem (ad D.L ℝ (cartier_operator_of_perfect_field b)).mulVecLin ⊥ (fun w hw => ?_) hz
  have : ad D.L ℚ b *ᵥ w = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw b) hb
  rw [Submodule.mem_bot, mulVecLin_apply, ad_rat_cast_2, ← map_mul_vec_eq_mul_vec_map_1, this]
  funext i; simp [cartier_operator_of_perfect_field]
theorem affine_mul_vec_eq_of_residue (o : D.lie_subspace_compatible (D.exists_common_valuation_denominator U) y) (h : x - y ∈ derivation_residue_set U) {z : complex_coordinate_condition D.n ℝ} (hz : z ∈ derivation_residue_set (D.exists_common_valuation_denominator U)) :
    affine_map_intertwines D.L x *ᵥ z = affine_map_intertwines D.L y *ᵥ z := by
  have e : ∀ z ∈ derivation_residue_set (D.exists_common_valuation_denominator U), ad D.L ℝ x *ᵥ z = ad D.L ℝ y *ᵥ z := fun z hz => by
    rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub_1]; exact adjoint_matrix_mul_vec h hz
  simp only [affine_map_intertwines, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  rw [e z hz, e _ (ad_mul_vec_mem_2 o hz)]

theorem valuation_derivation_basis_criterion (s2 : SiegelGeometry.paired_coordinate_locus_1) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (fd : F.multivariate_polynomial_hypothesis_2) : F.multivariate_polynomial_data_condition := by
  intro D P c U y c0 o
  obtain ⟨⟨N, d⟩, -, ⟨a, ha, hz⟩, option_equiv_left_rename_some, -⟩ := count_le_succ_height_mul_pi D U y o
  obtain ⟨s, z, finite_type_countable_fibre_relations, sp⟩ := exists_residue_spanning_family (D.exists_common_valuation_denominator U)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (sp hz)
  obtain ⟨B, hB⟩ := exists_uniform_lattice_bound_1 s2 P c0 (ν := ∑ i, |projective_line_zero_count (z i) ⬝ᵥ D.exists_exponential_summability y *ᵥ projective_line_zero_count (z i)|) (by positivity)
  refine ((fd D P c N c0).image2 (fun U' (w : Fin s → complex_coordinate_condition D.n ℤ) => D.analytic_sequence_of_auxiliary_hypotheses U' (∑ i, r i • projective_line_zero_count (P.1 *ᵥ w i)))
    (estimate_add_pairing_le B)).subset ?_
  rintro _ ⟨⟨γ, h, rfl⟩, _, ⟨x, hx, rfl⟩, pow_100⟩
  have hm : SurjectiveParabolicLieEndomorphism D.L (exists_congruent_lift_of_small_coordinates ℝ γ) := mul_ad_eq_ad_mul h
  have exists_rational_intertwiner_of_weight_vanishing : ∀ i, affine_map_intertwines D.L (arithmeticAction_1 γ x) *ᵥ projective_line_zero_count (γ.1 *ᵥ z i) = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ affine_map_intertwines D.L y *ᵥ projective_line_zero_count (z i) := fun i => by
    rw [cast_mul_vec, show arithmeticAction_1 γ x = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ x from rfl, hm.affine_map_intertwines (lift_mul_inv_and_inv_mul γ).1, mulVec_mulVec, mul_assoc, (lift_mul_inv_and_inv_mul γ).2, mul_one,
      ← mulVec_mulVec, projective_line_zero_count, affine_mul_vec_eq_of_residue option_equiv_left_rename_some hx.2 (mem_real_span_of_rational_duals (finite_type_countable_fibre_relations i))]
  refine ⟨_, ⟨matrix_condition_map h d, _, pow_100, (trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action h ((polynomial_continuity_2 D U y o).1 x hx).1).1⟩, fun i => P⁻¹.1 *ᵥ γ.1 *ᵥ z i,
    hB _ pow_100 _ _ (fun i => ?_) fun i => ?_, ?_⟩
  · rw [bilinear_form_eq_trace, exists_rational_intertwiner_of_weight_vanishing, cast_mul_vec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec _ (exists_congruent_lift_of_small_coordinates ℝ γ)ᵀ,
      mulVec_mulVec _ (_ * _) (exists_congruent_lift_of_small_coordinates ℝ γ), transpose_mul_form_mul_eq_1 h, ← bilinear_form_eq_trace]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |projective_line_zero_count (z i) ⬝ᵥ D.exists_exponential_summability y *ᵥ projective_line_zero_count (z i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · rw [exists_rational_intertwiner_of_weight_vanishing]
    refine (Submodule.span_le (p := Submodule.comap (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin
      (Submodule.span ℝ (Set.range fun l => projective_line_zero_count (γ.1 *ᵥ z l))))).2 ?_ (sp (mul_vec_mem_residue_set option_equiv_left_rename_some (mem_real_span_of_rational_duals (finite_type_countable_fibre_relations i))))
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l, cast_mul_vec _ _⟩
  · rw [(trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action h o).2.1]
    refine (chart_fiber_eq ?_).symm
    have : ∑ i, r i • projective_line_zero_count (P.1 *ᵥ P⁻¹.1 *ᵥ γ.1 *ᵥ z i) = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ (y - a) := by
      rw [← hr, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_mulVec _ P.1, Units.mul_inv, one_mulVec, cast_mul_vec, mulVec_smul]
    rw [this, mulVec_sub, show arithmeticAction_1 γ y = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ y from rfl, sub_sub_cancel]
    exact mem_residue_set_map ha

theorem exists_uniform_valuation_on_compact {K : Set (complex_coordinate_condition D.n ℝ)} (kX : K ⊆ D.X) (dot_product_ad_eq : IsCompact K) : ∃ c, 0 < c ∧ ∀ x ∈ K, D.CompatibleValuationFamily 1 c x := by
  have coeff_add_2 : Continuous fun x : complex_coordinate_condition D.n ℝ => ad D.L ℝ x := (matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional
  have cm : Continuous D.exists_exponential_summability := (continuous_const.mul (continuous_const.add ((coeff_add_2.pow 2).const_smul (2 : ℝ)))).neg
  obtain ⟨a, a0, ha⟩ := (dot_product_ad_eq.prod (isCompact_sphere (0 : complex_coordinate_condition D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.exists_exponential_summability p.1 *ᵥ p.2) (a := 0)
    (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd)).continuousOn fun p hp =>
      (matrix_pos_def_of_mem (kX hp.1)).dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)
  obtain ⟨B, hB⟩ := dot_product_ad_eq.exists_bound_of_continuousOn (f := fun x i j => D.exists_exponential_summability x i j) cm.continuousOn
  refine ⟨min (a / (D.n + 1)) (|B| + 1)⁻¹, by positivity, fun x hx => ⟨kX hx, fun _ => 1, ?_⟩⟩
  rw [show (1 : matrix_transformation_group D.n).1.map (Int.cast : ℤ → ℝ) = 1 from matrix_lift_one, transpose_one, one_mul, mul_one]
  refine ⟨(conjTranspose_eq_transpose_of_trivial _).symm.trans (matrix_pos_def_of_mem (kX hx)).1, fun _ => one_pos, fun i j => ?_,
    fun m => ?_⟩
  · have : |D.exists_exponential_summability x i j| ≤ |B| + 1 := (((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => D.exists_exponential_summability x i j) i)).trans
      ((hB x hx).trans (le_abs_self B))).trans (lt_add_one _).le
    exact (mul_le_mul (min_le_right _ _) this (abs_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · by_cases m0 : m = 0
    · simp [m0]
    have p := norm_pos_iff.2 m0
    have := ha (x, ‖m‖⁻¹ • m) ⟨hx, by simp [norm_smul, p.ne']⟩
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos p p)] at this
    have s : ∑ i, 1 * m i ^ 2 ≤ (D.n + 1) * (‖m‖ * ‖m‖) :=
      (Finset.sum_le_card_nsmul _ _ (‖m‖ * ‖m‖) fun i _ => by
        rw [one_mul, ← sq_abs, sq]; exact mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm m i)).trans (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith)
    refine (mul_le_mul (min_le_left _ _) s (by positivity) (by positivity)).trans (le_trans (le_of_eq ?_) this)
    field_simp
theorem local_orbit_comparison (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (ch : RationalBoxApproximation.differential_continuity_condition_36) (o : D.lie_subspace_compatible U y)
    (f : ∀ K ⊆ D.X, IsCompact K → (D.perturbed_intersection_bound (D.analytic_sequence_of_auxiliary_hypotheses U y) K).Finite) {U' : RootCorootAxioms D.n} (o' : D.lie_subspace_compatible U' x) {O : Set (complex_coordinate_condition D.n ℝ)}
    (op : IsOpen O) (mem_valuation_subring : x ∈ O) (p : matrix_transformation_group D.n → Prop) (a : ∀ γ, p γ → real_matrix_condition D.L D.y₀ γ)
    (h : ∀ v ∈ O ∩ D.analytic_sequence_of_auxiliary_hypotheses U' x, ∃ γ, p γ ∧ v ∈ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y) : ∃ γ, p γ ∧ D.analytic_sequence_of_auxiliary_hypotheses U' x ⊆ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y := by
  obtain ⟨_, ⟨-, γ, b, rfl⟩, c⟩ := (polynomial_continuity_2 D U' x o').2.2 _ _ (op.inter Metric.isOpen_ball) ⟨mem_valuation_subring, Metric.mem_ball_self one_pos⟩
    ((f _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right (ch D).2.2.1)).subset
      (Set.sep_subset _ fun Z => ∃ γ, p γ ∧ Z = arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y))
    (by rintro _ ⟨-, γ, b, rfl⟩; exact ⟨_, _, (trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (a γ b) o).1, (trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (a γ b) o).2.1⟩) fun v wed_100 => by
      obtain ⟨γ, b, c⟩ := h v ⟨wed_100.1.1, wed_100.2⟩
      exact ⟨_, ⟨⟨⟨γ, a γ b, rfl⟩, v, c, Metric.ball_subset_closedBall wed_100.1.2, wed_100.2.1⟩, γ, b, rfl⟩, c⟩
  exact ⟨γ, b, c⟩
theorem polynomial_elimination_of_continuity (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (ch : RationalBoxApproximation.differential_continuity_condition_36) (witt_linear_map : F.multivariate_polynomial_data_condition) : F.mv_polynomial_elimination_property := by
  intro D U y o
  have f : ∀ K ⊆ D.X, IsCompact K → (D.perturbed_intersection_bound (D.analytic_sequence_of_auxiliary_hypotheses U y) K).Finite := fun K a b =>
    let ⟨c, c0, h⟩ := exists_uniform_valuation_on_compact a b
    (witt_linear_map D 1 c U y c0 o).subset fun _ m => ⟨m.1, m.2.mono (Set.inter_subset_inter_right _ h)⟩
  exact ⟨f, fun M U' y' o' s => local_orbit_comparison lv polynomial_continuity_2 lie_compatible_arithmetic_action ch o f o' isOpen_univ trivial (· ∈ D.norm_kronecker_eq_mul M)
    (fun γ h => (((lv D M).1 γ).1 h).1) fun v wed_100 => let ⟨γ, a, w, b, e⟩ := s wed_100.2; ⟨γ, a, w, b, e.symm⟩⟩
theorem finite_add_order_of_nsmul_eq_zero (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (ch : RationalBoxApproximation.differential_continuity_condition_36) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) : F.exists_general_position_point_in_open := by
  rintro D U y O o op ⟨x, mem_valuation_subring, hx⟩
  by_contra ne
  have weighted_projectors_mul_inverse : ∀ γ ∈ D.norm_kronecker_eq_mul 3, real_matrix_condition D.L D.y₀ γ := fun γ h => (((lv D 3).1 γ).1 h).1
  obtain ⟨o', em⟩ := (polynomial_continuity_2 D U y o).1 x hx
  obtain ⟨γ, ⟨a, b⟩, c⟩ := local_orbit_comparison lv polynomial_continuity_2 lie_compatible_arithmetic_action ch o (coordinate_bound_of_growth D U y o).1 o' op mem_valuation_subring
    (fun γ => γ ∈ D.norm_kronecker_eq_mul 3 ∧ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y ≠ D.analytic_sequence_of_auxiliary_hypotheses U y) (fun γ h => weighted_projectors_mul_inverse γ h.1) fun v wed_100 => by
      rw [chart_fiber_eq hx.2] at wed_100
      by_contra z
      refine ne ⟨v, wed_100.1, wed_100.2, fun γ a m => by_contra fun e => z ⟨γ⁻¹, ⟨inv_mem a, fun e' => e ?_⟩, _, m, ?_⟩⟩
      · conv_lhs => rw [← e', Set.image_image]
        simp only [← matrix_mul_action_eq_comp_apply, mul_inv_cancel, one_matrix_action, Set.image_id']
      · rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action]
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (weighted_projectors_mul_inverse γ a) o
  rw [t2] at b c
  have m := c (mem_analytic_sequence_of_transform hx.1)
  obtain ⟨ist_100, e2⟩ := (polynomial_continuity_2 D _ _ t1).1 x m
  rw [← chart_fiber_eq m.2] at b c
  exact b ((((polynomial_continuity_2 D U x o').2.1 _ ist_100 c).2 (by rw [e2, matrix_submodule_bound_combined, em])).symm.trans (chart_fiber_eq hx.2))
end local_approximation_bound

end finite_scale_index
