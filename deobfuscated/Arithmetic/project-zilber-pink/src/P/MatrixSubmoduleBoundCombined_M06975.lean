import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.ExistsFixedTripotentOfIdempotent_M45514

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.MatrixEntryBound
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : IsHypersurfacePresentation} {N : Fin a → complex_coordinate_condition D.n ℚ} {R : ℕ} {x y y' w : complex_coordinate_condition D.n ℝ}

theorem ad_int_cast_real (z : V a) : ad D.L ℂ (complex_linear_combination_1 N z) = ∑ j, z j • (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := by
  simp only [complex_linear_combination_1, ad_sum_1, ad_smul_of_comm_ring]
  refine sum_congr rfl fun j _ => congrArg _ (Matrix.ext fun p q => ?_)
  simp [ad, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, Matrix.sum_apply]
theorem matrix_submodule_bound_combined (h : lie_index_condition R N) (z z' h_loc_21597 : V a) : ad D.L ℂ (complex_linear_combination_1 N z) * ad D.L ℂ (complex_linear_combination_1 N z') * ad D.L ℂ (complex_linear_combination_1 N h_loc_21597) = 0 := by
  simp only [ad_int_cast_real, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (h.2.2 _ _ _).2, map_zero, smul_zero, sum_const_zero]
theorem add (h : lie_index_condition R N) (z z' : V a) : D.e2 (complex_linear_combination_1 N (z + z')) = D.e2 (complex_linear_combination_1 N z) * D.e2 (complex_linear_combination_1 N z') := by
  have k : Commute (ad D.L ℂ (complex_linear_combination_1 N z)) (ad D.L ℂ (complex_linear_combination_1 N z')) := by
    rw [ad_int_cast_real, ad_int_cast_real]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, (h.2.2 i j i).1, ad_zero_2])
  show scaled_matrix_intertwining _ = scaled_matrix_intertwining _ * scaled_matrix_intertwining _
  rw [← scaled_intertwining_add k (matrix_submodule_bound_combined h _ _ _) (matrix_submodule_bound_combined h _ _ _)]
  simp only [ad_int_cast_real, Pi.add_apply, add_smul, sum_add_distrib]
theorem power_series_map_of_derivations (h : lie_index_condition R N) (hx : x ∈ D.X) {z z' : V a} (t : D.PeriodUniformization (complex_linear_combination_1 N z) x y) : D.PeriodUniformization (complex_linear_combination_1 N z') y y' ↔ D.PeriodUniformization (complex_linear_combination_1 N (z' + z)) x y' := by
  have weighted_projectors_mul_inverse := fun z => (zilber_pink_height_bound_holds_2 D).1 (complex_linear_combination_1 N z) ((pow_three' _).trans (matrix_submodule_bound_combined h z z z))
  have := (((zilber_pink_height_bound_holds_2 D).2.2 x hx).2.2.2 _ y (weighted_projectors_mul_inverse z) t).2.1 _ y' (weighted_projectors_mul_inverse z')
  rwa [← add h] at this
theorem separable_extension_valuation_aux (hx : x ∈ D.X) : D.PeriodUniformization (complex_linear_combination_1 N 0) x x := ⟨hx, by simp [complex_linear_combination_1, e2, ad_zero_2]⟩
theorem ex (h : lie_index_condition R N) (zero_free_polydisc_iff_ring_bifiltration : ∀ j, AlgebraicCoordinateData (cartier_operator_of_perfect_field (N j))) (hx : x ∈ D.X) (z : V a) (i : ∀ j, 0 ≤ (z j).im) : ∃ y, D.PeriodUniformization (complex_linear_combination_1 N z) x y := by
  rw [← univ_sum_single z]
  refine Finset.induction_on univ ⟨x, separable_extension_valuation_aux hx⟩ fun j s u ⟨y, t⟩ => ?_
  obtain ⟨y', t'⟩ := zero_free_polydisc_iff_ring_bifiltration j _ (i j) y t.1
  exact ⟨y', sum_insert (f := fun j => Pi.single j (z j)) u ▸ (power_series_map_of_derivations h hx t).1 (by simpa [complex_linear_combination_1, Pi.single_apply] using t')⟩
theorem sum_imaginary_smul_eq (c : ℂ) (r : Fin a → ℝ) : (complex_linear_combination_1 N fun j => c * r j) = c • block_mem_lie_algebra_iff (U (cartier_operator_of_perfect_field ∘ N) r) := funext fun i => by
  simp [complex_linear_combination_1, U, block_mem_lie_algebra_iff, mul_sum, mul_assoc]
theorem local_condition_of_not_dvd {r : Fin a → ℝ} : coordinate_comparison (cartier_operator_of_perfect_field ∘ N) r x y ↔ D.PeriodUniformization (complex_linear_combination_1 N fun j => I * r j) x y := by rw [sum_imaginary_smul_eq, coordinate_comparison]
theorem projection_app_unit (l : D.n ≤ X) (h : has_normalized_inverse_data X k (D.exists_exponential_summability y)) (v : complex_coordinate_condition D.n ℂ) : exi_107 D y v ≤ (X : ℝ) ^ (k + 2) * ‖v‖ ^ 2 := by
  have s : ∀ (f : Fin D.n → ℂ) (c : ℝ), 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖∑ i, f i‖ ≤ X * c := fun f c c0 u =>
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => u i).trans (by simp; gcongr))
  refine (Complex.re_le_norm _).trans ((s _ (‖v‖ * (X * (X ^ k * ‖v‖))) (by positivity) fun i => ?_).trans_eq (by ring))
  rw [norm_mul, Pi.star_apply, norm_star]
  refine mul_le_mul (norm_le_pi_norm v i) (s _ _ (by positivity) fun j => ?_) (norm_nonneg _) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul ((Complex.norm_real _).trans_le (h i j)) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
theorem evaluation_eq_quadratic_form : exi_107 D y (block_mem_lie_algebra_iff w) = w ⬝ᵥ D.exists_exponential_summability y *ᵥ w := by rw [exi_107, ← complexify_mul_vec_1]; simp [dotProduct, block_mem_lie_algebra_iff]
theorem translated_coordinate_estimate (shifted_commutator_sandwich_eq_zero : coordinate_field) (s1 : coordinate_degree_condition) (g : TranslatedThresholdFamily D R) (r : R ≤ X) {e h f : complex_coordinate_condition D.n ℝ} (integer_matrix_certificate_spec : IndicatorDecomposition e h f) (chart_linear_comp_eq_transition : AlgebraicCoordinateData e) (n1 : ‖e‖ ≤ X) (power_growth_estimate_of_le_pow : ‖h‖ ≤ X)
    (polynomial_bound_by_sixth_power : ‖f‖ ≤ X) (hx : x ∈ D.X) (m : has_normalized_inverse_data X 5 (D.exists_exponential_summability x)) {t : ℝ} (t0 : 0 ≤ t) (tr : D.PeriodUniformization (I • block_mem_lie_algebra_iff (t • e)) x y) {c : ℤ} (max_le_norm_shift_add : analytic_shift_condition h c w)
    (eight_mul_sq_le_add_three_cube : coordinate_scale_bound X 1 w) : (w ⬝ᵥ D.exists_exponential_summability y *ᵥ w) * (1 + t) ^ c ≤ exists_ring_maps_with_nilpotent_images 6 X := by
  rw [show I • block_mem_lie_algebra_iff (t • e) = (I * t) • block_mem_lie_algebra_iff e from funext fun i => by simp [block_mem_lie_algebra_iff, mul_assoc]] at tr
  have b : ContainsSpecialLinear_1 X := le_trans g.cont_diff_at_smul_fderiv_apply.1 r
  have scaled_sq_le_base_constant : X ≤ X ^ 8 := (pow_one X).symm.trans_le (exists_integral_regular_representation b (by decide))
  have scaled_product_le_constant : (X : ℝ) ≤ (X ^ 8 : ℕ) := Nat.cast_le.2 scaled_sq_le_base_constant
  have auxiliary_height_bound := term_le_fibre_bound 5 X
  have nb : exists_ring_maps_with_nilpotent_images 4 (X ^ 8) * X ^ 2 ≤ exists_ring_maps_with_nilpotent_images 6 X := ((Nat.mul_le_mul ((valuation_refinement_mono_1 4 (eip_100 b)).trans_eq (refinement_add 4 1 X).symm)
    (Nat.pow_le_pow_left auxiliary_height_bound 2)).trans_eq (pow_succ' ..).symm).trans ((exists_integral_regular_representation (le_trans b auxiliary_height_bound) (by decide)).trans (eip_100 (le_trans b auxiliary_height_bound)))
  rw [← evaluation_eq_quadratic_form]
  refine (s1 D _ _ _ _ _ t (le_trans b scaled_sq_le_base_constant) (projective_field_condition_mono g.cont_diff_at_smul_fderiv_apply.2 (r.trans scaled_sq_le_base_constant)) (mem_homogeneous_system_1 tr.1) integer_matrix_certificate_spec (n1.trans scaled_product_le_constant) (power_growth_estimate_of_le_pow.trans scaled_product_le_constant) (polynomial_bound_by_sixth_power.trans scaled_product_le_constant) t0
    (fun v => ((shifted_commutator_sandwich_eq_zero D R _ g integer_matrix_certificate_spec.1 chart_linear_comp_eq_transition t t0 _ hx _ tr).1 v).trans ((mul_le_mul_of_nonneg_left (projection_app_unit (g.cont_diff_at_smul_fderiv_apply.2.1.trans r) m v) R.cast_nonneg).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 r) (by positivity)).trans_eq (by push_cast; ring)))) _ _ max_le_norm_shift_add).trans
    (le_trans ?_ (Nat.cast_le.2 nb))
  rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg X.cast_nonneg).2 fun r => (eight_mul_sq_le_add_three_cube r).trans_eq (pow_one _)
theorem exi_200 {e h f : complex_coordinate_condition D.n ℚ} (t : IndicatorDecomposition e h f) : IndicatorDecomposition (cartier_operator_of_perfect_field e) (cartier_operator_of_perfect_field h) (cartier_operator_of_perfect_field f) :=
  ⟨eventually_cubic_difference_relation t.1, by rw [real_ad_rat, t.2.1], by rw [real_ad_rat, t.2.2.1]; ext; simp [cartier_operator_of_perfect_field], by rw [real_ad_rat, t.2.2.2]; ext; simp [cartier_operator_of_perfect_field]⟩
theorem translated_threshold_lie_estimate (shifted_commutator_sandwich_eq_zero : coordinate_field) (s1 : coordinate_degree_condition) (hg : lie_matrix_subgroup) (sl : joint_eigenvalue_integrality_and_bound) (g : TranslatedThresholdFamily D R) (padic_value_prime_zpow : lie_index_condition R N) (zero_free_polydisc_iff_ring_bifiltration : ∀ j, AlgebraicCoordinateData (cartier_operator_of_perfect_field (N j)))
    {t : Fin a → ℝ} (ana_103 : Antitone t) (t0 : ∀ j, 0 ≤ t j) (hx : x ∈ D.X) (real_coordinates : ‖x‖ ≤ R) (tr : D.PeriodUniformization (complex_linear_combination_1 N fun j => I * t j) x y) :
    derivation_order_submodule (A 3 R) y := by
  obtain ⟨h, f, P, l, sh, sf, d, sp, H⟩ := sl D R a N g.cont_diff_at_smul_fderiv_apply.1 g.cont_diff_at_smul_fderiv_apply.2 padic_value_prime_zpow zero_free_polydisc_iff_ring_bifiltration
  have r : R < A 1 R := lt_ack_right 6 R
  have add_le_mul_add_div : ack 6 (A 1 R) ≤ A 3 R := (lt_ack_right 6 _).le
  generalize A 1 R = X at *
  have b : ContainsSpecialLinear_1 X := le_trans g.cont_diff_at_smul_fderiv_apply.1 r.le
  have b' : 65536 ≤ X := b
  have cont_diff_at_smul_fderiv_apply : projective_point_field_condition D.L X := projective_field_condition_mono g.cont_diff_at_smul_fderiv_apply.2 r.le
  have n := cont_diff_at_smul_fderiv_apply.1
  have r' : (R : ℝ) + 1 ≤ X := by exact_mod_cast r
  have deformed_anticommutator : (X : ℝ) ^ 2 ≤ exists_ring_maps_with_nilpotent_images 2 X := ana_101 b (by nlinarith)
  have x1 : (X : ℝ) + 1 ≤ exists_ring_maps_with_nilpotent_images 2 X := by nlinarith [exists_rescaled_parameter_bounds b]
  have bp : has_normalized_inverse_data X 1 (SiegelGeometry.real_matrix_of_int P) := fun i j => local_parameter (sp i j)
  have chart_linear_comp_eq_transition : ∀ k, AlgebraicCoordinateData (U (cartier_operator_of_perfect_field ∘ N) (exi_103 k)) := fun k w i x hx => sum_imaginary_smul_eq w (exi_103 k) ▸ ex padic_value_prime_zpow zero_free_polydisc_iff_ring_bifiltration hx _ fun j => by
    rw [exi_103]; split_ifs <;> simpa using i
  have integer_matrix_certificate_spec : ∀ k, IndicatorDecomposition (U (cartier_operator_of_perfect_field ∘ N) (exi_103 k)) (cartier_operator_of_perfect_field (h k)) (cartier_operator_of_perfect_field (f k)) := fun k => map_partial_sum N k ▸ exi_200 (H k).1
  have max_le_norm_shift_add : ∀ m i, analytic_shift_condition (cartier_operator_of_perfect_field (h m)) (l m i) ((SiegelGeometry.real_matrix_of_int P)ᵀ i) := fun m i => by
    convert ((H m).2.2.2 i).1 using 1; ext; simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, SiegelGeometry.real_matrix_of_int]
  have x0 := term_le_fibre_bound 2 X
  have s : AnalyticParametrization (exists_ring_maps_with_nilpotent_images 2 X) (cartier_operator_of_perfect_field ∘ N) (fun k => cartier_operator_of_perfect_field (h k)) (SiegelGeometry.real_matrix_of_int P) (SiegelGeometry.real_matrix_of_int P)⁻¹ fun i k => l k i :=
    ⟨le_trans b x0, projective_field_condition_mono cont_diff_at_smul_fderiv_apply x0, mul_nonsing_inv _ (by rw [det_eq_vandermonde_sum]; exact (Int.cast_ne_zero.2 d).isUnit), max_le_norm_shift_add, fun i k j => ((H k).2.2.2 i).2 j,
      fun k => (H k).2.1, ⟨bp.up (ana_101 b (by nlinarith)), (bp.exi_104 b n d).up (ana_101 b (by nlinarith)),
      (normalized_inverse_lie_matrix b cont_diff_at_smul_fderiv_apply).up (ana_101 b (by nlinarith)),
      fun k => (quadratic_forms_eq_sum_embeddings (sh k)).trans x1⟩, fun x hx r => ⟨fun tendsto_inv_pow_at_top_zero => (ex padic_value_prime_zpow zero_free_polydisc_iff_ring_bifiltration hx (fun j => I * r j) fun j => by simpa using tendsto_inv_pow_at_top_zero j).imp
        fun _ t => local_condition_of_not_dvd.2 t, fun y t r' y' => by simpa only [local_condition_of_not_dvd, Pi.add_def, Complex.ofReal_add, mul_add] using power_series_map_of_derivations padic_value_prime_zpow hx (local_condition_of_not_dvd.1 t)⟩,
      fun Y c k x hx m t t0 y tr i => have c' : (exists_ring_maps_with_nilpotent_images 2 X : ℝ) ≤ Y := Nat.cast_le.2 c
        le_of_eq_of_le (by rw [q, Matrix.mul_assoc]; rfl) (translated_coordinate_estimate shifted_commutator_sandwich_eq_zero s1 g (r.le.trans (x0.trans c)) (integer_matrix_certificate_spec k) (chart_linear_comp_eq_transition k) ((exists_fixed_tripotent_of_idempotent (padic_value_prime_zpow.1.trans r.le) (fun j => (quadratic_forms_eq_sum_embeddings (padic_value_prime_zpow.2.1 j)).trans r') k).trans (deformed_anticommutator.trans c'))
         
          (((quadratic_forms_eq_sum_embeddings (sh k)).trans x1).trans c') (((quadratic_forms_eq_sum_embeddings (sf k)).trans x1).trans c') hx m t0 (by rwa [coordinate_comparison, common_quadratic_bound] at tr) (max_le_norm_shift_add k i)
            fun r => bp.up ((ana_101 b (by nlinarith)).trans c') r i),
      fun k => hg D _ _ _ (integer_matrix_certificate_spec k) (chart_linear_comp_eq_transition k)⟩
  have v := s.all hx ((normalized_inverse_data_of_eval b cont_diff_at_smul_fderiv_apply bp (real_coordinates.trans (by linarith))).up (ana_101 b (by nlinarith))) (dist_le_of_approximates_linear ana_103 t0) (fun k c => dif_neg (by omega))
    a 0 (zero_add a) y (local_condition_of_not_dvd.2 (by simpa using tr))
  refine ⟨tr.1, P, d, fun i j => (sp i j).trans (Nat.cast_le.2 ((lt_ack_right 6 X).le.trans add_le_mul_add_div)), (s.up (term_le_fibre_bound _ _)).fin v ?_⟩
  rw [← refinement_add, ← refinement_add]
  exact (refinement_bound_le (by have := padic_value_prime_zpow.1; omega)).trans add_le_mul_add_div
theorem mem_of_iterate_smul_relation (shifted_commutator_sandwich_eq_zero : coordinate_field) (s1 : coordinate_degree_condition) (hg : lie_matrix_subgroup) (sl : joint_eigenvalue_integrality_and_bound) : theta_locus_cardinality_criterion := fun D R a N g padic_value_prime_zpow zero_free_polydisc_iff_ring_bifiltration t t0 x hx real_coordinates y tr =>
  translated_threshold_lie_estimate (N := N ∘ Tuple.sort (-t)) shifted_commutator_sandwich_eq_zero s1 hg sl g ⟨padic_value_prime_zpow.1, fun _ => padic_value_prime_zpow.2.1 _, fun _ _ _ => padic_value_prime_zpow.2.2 _ _ _⟩ (fun _ => zero_free_polydisc_iff_ring_bifiltration _)
    (t := t ∘ Tuple.sort (-t)) (fun _ _ e => neg_le_neg_iff.1 (Tuple.monotone_sort (-t) e)) (fun _ => t0 _) hx real_coordinates
    (by rw [complex_linear_combination_1] at tr ⊢; rwa [← Equiv.sum_comp (Tuple.sort (-t))] at tr)

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.MatrixEntryBound
