import P.ProjectiveImageOfSpec_M02990
import P.IsIntegralOfPrimeLocalTests_M89906
import P.NormKroneckerEqMul_M18682

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.S
open SiegelGeometry is_admissible_matrix is_admissible_matrix.MultivariatePolynomialRelations
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le)
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images

section
variable {i j R a b : ℕ}
theorem ad (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a + b) :=
  (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))
theorem exists_bounded_conjugate_cocharacter (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a * b) :=
  (h.mono (le_max_left _ _)).mul (h'.mono (le_max_right _ _))
theorem chart_linear_comp_eq_transition (h : Le i R a) (h' : Le j R b) : Le (max i j + 2) R (a ^ b) :=
  (h.mono (le_max_left _ _)).pow (h'.mono (le_max_right _ _))
theorem bounded_separating_coordinates (k : ℕ) (h : Le i R a) : Le (k + i) R (exists_ring_maps_with_nilpotent_images k a) := fun hR => (PolynomialMatrix_4.matrix_diff_mono k (h hR)).trans (PolynomialMatrix_4.map_polynomial_map _ _ _).le
theorem exists_uniform_valuation_bound_of_is_algebraic (a N x : ℕ) : a * (N + 2) ^ x + 1 ≤ (N + 2) ^ (a + x) := by
  have h1 : a + 1 ≤ (N + 2) ^ a := Nat.lt_pow_self (by omega)
  have h2 : 1 ≤ (N + 2) ^ x := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  nlinarith
theorem box_mono (n N e : ℕ) : (box n ((N + 2) ^ e)).card ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n)))) := by
  have := exists_uniform_valuation_bound_of_is_algebraic 2 N e
  rw [box, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _
end

def finite_polynomial_condition_3 : Prop := ∀ g M, Ari_100 6 g M → ∀ r R, rep_top_eq_smul g r M R → ∃ e ≤ E 29 R, matrix_growth_condition g r e
def boolean_condition : Prop := ∀ g M, Ari_100 6 g M → ∀ r 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲), D.Spec

theorem aeval_vanishes_iff_of_ordered_iso (cn : period_matrix_condition) {g r M R : ℕ} (height_succ_le_pow_two : Ari_100 6 g M) (exists_common_period_mod_ideal : rep_top_eq_smul g r M R) (δ : ℕ) :
    polynomial_degree_condition_137 g r M δ (exists_ring_maps_with_nilpotent_images (Fintype.card Empty + 40) (δ + 1 + Fintype.card Empty + E 9 R)) := fun L β S f Q a1 a2 a3 le_one_sub_inv_mul => by
  obtain ⟨p, evr_100, -, -, T, d, blm_100, -, def_100, -, -, par_102, auxiliary_height_bound⟩ := cn g M height_succ_le_pow_two r R exists_common_period_mod_ideal δ 1 Empty L β 1 S (fun _ => Empty.elim) f Q one_pos
    le_rfl a1 a2 (fun p hp => ⟨⟨(a3 p hp).1.1, p, (a3 p hp).1, fun i j => by simp⟩, (a3 p hp).2.1, (a3 p hp).2.2 _,
      fun i => i.elim⟩) (by rw [Real.one_rpow, mul_one]; exact Nat.cast_lt.2 le_one_sub_inv_mul)
  exact ⟨p, evr_100, T, blm_100, def_100, par_102, fun t ht => ⟨(auxiliary_height_bound t ht).1, _, (auxiliary_height_bound t ht).2⟩⟩

theorem double_pair_locus_is_algebraic {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.Alg_100 := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have hζ : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [is_admissible_matrix.B.ex_pow_eq_imaginary_unit, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (mul_ne_zero two_ne_zero (pow_ne_zero 2 hM)), ex, mul_one, Complex.exp_two_pi_mul_I]
  exact mem_algebraicClosure_iff.2 ⟨_, (Polynomial.monic_X_pow_sub_C (1 : ℚ) (n := 2 * M ^ 2) (by positivity)).ne_zero, by
    rw [map_sub, map_pow, Polynomial.aeval_X, hζ, map_one, map_one, sub_self]⟩

theorem scale_separation_estimates_1 {R R' Q n M i x r w e c z N B : ℕ} (hR : ContainsSpecialLinear_1 R') (h : R ≤ R') (hQ : Q ≤ R') (hn : n ≤ R) (hM : M ≤ R) (hi : i ≤ R)
    (hr : r ≤ R) (hx : x ≤ r * r + 1) (he : e ≤ R') (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hz : z = 0) (hw : w ≤ R)
    (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))))) : c * B + 1 ≤ (N + 2) ^ exists_ring_maps_with_nilpotent_images 99 R' ∧
      (w + 1) * (exists_ring_maps_with_nilpotent_images (z + 40) (R + (4 * (n * n) + 1) * 2 + 1 + z + Q) * (i ^ x * (c * B))) + 1 ≤ (N + 2) ^ exists_ring_maps_with_nilpotent_images 99 R' := by
  subst hz
  have A : ∀ {a}, a ≤ R → Le 0 R' a := fun a => .measure_singleton_eq_zero (a.trans h)
  have n0 : Le 0 R' 0 := .exists_exponential_counting_parameters
  have n1 : Le 0 R' 1 := .exists_exponential_counting_parameters
  have power_growth_estimate_of_le_pow : Le 0 R' 2 := .exists_exponential_counting_parameters
  have eight_mul_sq_le_add_three_cube : Le 0 R' 4 := .exists_exponential_counting_parameters
  have complex_of_rooted_direction_system : Le 2 R' x := (ad (exists_bounded_conjugate_cocharacter (A hr) (A hr)) n1).hei_100 hx
  have cg : Le 6 R' c := ((exists_bounded_conjugate_cocharacter (A hi).norm_group_error_le (chart_linear_comp_eq_transition (exists_bounded_conjugate_cocharacter eight_mul_sq_le_add_three_cube (A hM)) (exists_bounded_conjugate_cocharacter complex_of_rooted_direction_system (A hi)))).hei_100 hc).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 R' _ := (exists_bounded_conjugate_cocharacter (ad power_growth_estimate_of_le_pow (Le.measure_singleton_eq_zero (j := 0) he)) (exists_bounded_conjugate_cocharacter (exists_bounded_conjugate_cocharacter c2 c2) (exists_bounded_conjugate_cocharacter c2 c2))).mono (by norm_num)
  have fin : ∀ a, Le 98 R' a → a * B + 1 ≤ (N + 2) ^ exists_ring_maps_with_nilpotent_images 99 R' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((exists_uniform_valuation_bound_of_is_algebraic _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (h.add ce hR)))
  have submodule_size_bound : Le 60 R' _ := (bounded_separating_coordinates (0 + 40) (ad (ad (ad (ad (A le_rfl) (exists_bounded_conjugate_cocharacter (ad (exists_bounded_conjugate_cocharacter eight_mul_sq_le_add_three_cube (exists_bounded_conjugate_cocharacter (A hn) (A hn))) n1) power_growth_estimate_of_le_pow)) n1) n0)
    (Le.measure_singleton_eq_zero (j := 0) hQ))).mono (by norm_num)
  generalize exists_ring_maps_with_nilpotent_images (0 + 40) _ = K at submodule_size_bound ⊢
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_
    (fin _ ((exists_bounded_conjugate_cocharacter (ad (A hw) n1) (exists_bounded_conjugate_cocharacter submodule_size_bound (exists_bounded_conjugate_cocharacter (chart_linear_comp_eq_transition (A hi) complex_of_rooted_direction_system) cg))).mono (by norm_num)))⟩
  ring

theorem polynomial_arithmetic_of_finite_bounds (f : PolynomialMatrix_4.ThetaLevelHypotheses) (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion) (exists_congruent_lift_of_small_coordinates : square_corner_number_field_polynomial_condition) (cn : period_matrix_condition) (al : boolean_condition) (ms : finite_polynomial_condition_3) :
    orbit_image_count_and_theta_bound := fun g M lv r 𝔲 D R exists_common_period_mod_ideal N => by
  have height_succ_le_pow_two : Ari_100 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨exists_common_period_mod_ideal, f1, f2, -⟩ := exists_common_period_mod_ideal
  have hg := (exists_congruent_lift_of_small_coordinates g M height_succ_le_pow_two).good
  obtain ⟨m1, dot_product_singleton_words⟩ := (exists_congruent_lift_of_small_coordinates g M height_succ_le_pow_two).pure.1.1.le
  have hR : ContainsSpecialLinear_1 R := lv.indexed_integral_expression.mono (m1.trans exists_common_period_mod_ideal.1)
  obtain ⟨e, e1, ms⟩ := ms g M height_succ_le_pow_two r R exists_common_period_mod_ideal
  obtain ⟨Γ, g1, hΓ⟩ := (exists_block_matrix_of_scale_conditions G l b).exists_bounded_laurent_representatives (g := g) (r := r) lv.1 (dvd_trans ⟨2, rfl⟩ hg.field_tower_polynomial_criterion.2.1)
  have hs := al g M height_succ_le_pow_two r 𝔲 D
  have nu := fun w (hw : w ≤ R) => scale_separation_estimates_1 (i := Fintype.card (FiniteRelationWitnesses g M)) (x := Fintype.card (analytic_index_space r)) (hR.E 29) (PolynomialMatrix_4.le_expansion 29 R)
    (PolynomialMatrix_4.exp_bound_mono (show 9 ≤ 29 by norm_num) R) exists_common_period_mod_ideal.2 (m1.trans exists_common_period_mod_ideal.1) (by simpa [two_mul] using dot_product_singleton_words.trans exists_common_period_mod_ideal.1)
    ((Nat.le_add_left _ _).trans exists_common_period_mod_ideal.2) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) e1
    (g1.trans_eq (by rw [Fintype.card_prod])) Fintype.card_empty hw (box_mono (g + r) N e)
  have up : (N + 2) ^ exists_ring_maps_with_nilpotent_images 99 (E 29 R) ≤ (N + 2) ^ E 30 R :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (PolynomialMatrix_4.con_101 (k := 29) hR fun _ => le_rfl)
  refine ⟨(bounded_family_card_le G l b weighted_product_pos_and_bound hg ms hΓ D N).trans ((Nat.le_succ _).trans ((nu 0 R.zero_le).1.trans up)), fun S h1 h2 c => ?_⟩
  have sum_mul_map_sub_sum := (hs.sub S h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, projection_eq_of_bracket_eq_zero⟩, -⟩, transpose_mul_form_eq_form_mul⟩ := projective_image_of_spec f D.model hs (double_pair_locus_is_algebraic lv.1) h1 rfl
    (bounded_family_coordinate_estimate G l b weighted_product_pos_and_bound hg ms hΓ D (aeval_vanishes_iff_of_ordered_iso cn height_succ_le_pow_two exists_common_period_mod_ideal _) (fun i => (f2 i).trans le_self_add) le_add_self sum_mul_map_sub_sum.1 h2) c
  rw [Fintype.card_fun (α := analytic_index_space r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((PolynomialMatrix_4.finite_family_element.independent_germ_family_bound f D.model sum_mul_map_sub_sum).trans ((Fintype.card_fin _).trans_le f1))).2.trans up),
    projection_eq_of_bracket_eq_zero⟩, fun _ => trivial⟩, transpose_mul_form_eq_form_mul⟩

end differentiable_function_integral_estimate.S
