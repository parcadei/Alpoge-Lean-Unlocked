import P.ArithmeticFunctionFamily_M02216
import P.ValuationBoundOfFourTermRelation_M18263

set_option autoImplicit false
namespace PolynomialMatrix_4.U
open SiegelGeometry

theorem ackermann_step_le (m : ℕ) {a y : ℕ} (h : a ≤ ack (m + 1) y) : ack m a ≤ ack (m + 1) (y + 1) := by
  rw [ack_succ_succ]; exact ack_le_ack le_rfl h
theorem error_le_of_box_approximation (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := iterate_le_ackermann_2 (lt_ack_right 5 R).le k
def A (m x k a : ℕ) : Prop := a ≤ ack (m + 6) (x + k)
namespace A
variable {m x k a : ℕ}
theorem mono {k' : ℕ} (h : A m x k a) (hk : k ≤ k' := by norm_num) : A m x k' a :=
  h.trans (ack_le_ack le_rfl (Nat.add_le_add_left hk x))
theorem measure_singleton_eq_zero (h : a ≤ x) : A m x k a := h.trans ((Nat.le_add_right x k).trans (lt_ack_right _ _).le)
theorem le_succ_of_le_ack {r : ℕ} (h : A m x k a) (hr : r ≤ m + 5 := by norm_num) : A m x (k + 1) (ack r a) :=
  (ack_le_ack hr le_rfl).trans (ackermann_step_le (m + 5) h)
theorem map_bilinear_expression (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) (h : a ≤ E 1 (_root_.ack (m + 6) (x + k))) : A m x (k + 2) a := by
  have h1 : A m x (k + 1) (_root_.ack (m + 6) (x + k) + 2 * 1) := by
    refine le_trans ?_ (le_succ_of_le_ack (r := 2) (show A m x k _ from le_rfl) (by omega))
    rw [ack_two]; omega
  exact (h.trans (error_le_of_box_approximation 1 _)).trans (h1.le_succ_of_le_ack (by omega))
theorem exi_138 (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) : ContainsSpecialLinear_1 (_root_.ack (m + 6) (x + k)) := uniform_arithmetic_bounds.mono (measure_singleton_eq_zero le_rfl)
theorem bounded_aeval_of_common_denominator (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) (h : Le 99 (_root_.ack (m + 6) (x + k)) a) : A m x (k + 2) a := map_bilinear_expression uniform_arithmetic_bounds (valuation_comparison_of_relations (exi_138 uniform_arithmetic_bounds) h)
theorem exists_ring_maps_with_nilpotent_images {n : ℕ} (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) (hn : A m x k n) (h : A m x k a) : A m x (k + 2) (exists_ring_maps_with_nilpotent_images n a) :=
  map_bilinear_expression uniform_arithmetic_bounds ((refinement_mono_left hn _).trans (matrix_diff_mono _ h))
theorem decode_assignment (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) (h : A m x k a) : A m x (k + 2) (E 1 a) := map_bilinear_expression uniform_arithmetic_bounds (bound_mono_right 1 h)
end A

theorem kronecker_factor_dvd_of_le {g g' : ℕ} (h : g ≤ g') : norm_kronecker_eq_mul g ∣ norm_kronecker_eq_mul g' :=
  Nat.factorial_dvd_factorial (ack_le_ack le_rfl (Nat.add_le_add_right h 99))
theorem contains_special_linear_of_level_dvd {g M : ℕ} (hM : 0 < M) (hd : norm_kronecker_eq_mul g ∣ M) : ContainsSpecialLinear_1 M ∧ g ≤ M := by
  have h := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd)
  refine ⟨le_trans ?_ h, (Nat.le_add_right g 99).trans ((lt_ack_right 5 _).le.trans h)⟩
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) (show 14 ≤ g + 99 by omega))
  rw [ack_three]; norm_num

theorem locus_degree_bound.mono {g M D D' : ℕ} {V : Set (WittCoordinateLift g)} (h : locus_degree_bound M D V) (hD : D ≤ D') : locus_degree_bound M D' V :=
  let ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := h; ⟨Θ, ⟨⟨k, h1.trans hD, h2⟩, h3⟩, h4⟩

theorem separating_levels_of_arithmetic_bounds (key : arithmetic_family_specialization_condition) (lv : multivariate_polynomial_condition_14) (par : polynomial_identity_condition_1) (down : mv_polynomial_elimination_condition) (polynomial_estimate_of_height_data : polynomial_support_condition_6) {g M : ℕ} (hM : 0 < M) (hd : norm_kronecker_eq_mul g ∣ M) (e : ℕ)
    (V : Set (WittCoordinateLift g)) (hV : Sub M V) (he : complex_set_ideal_degree_condition Set.univ M (mollify_support_and_fderiv M V) (e : ℕ) V) : locus_degree_bound M (ack 6 (e + M + 40)) V := by
  obtain ⟨bM, polynomial_size_bound_5⟩ := contains_special_linear_of_level_dvd hM hd
  have uniform_arithmetic_bounds : ContainsSpecialLinear_1 (e + M) := bM.mono (Nat.le_add_left _ _)
  have commute_ad : ∀ {k}, A 0 (e + M) k e := A.measure_singleton_eq_zero (Nat.le_add_right _ _)
  have xM : ∀ {k}, A 0 (e + M) k M := A.measure_singleton_eq_zero (Nat.le_add_left _ _)
  have conditional_height_data : ∀ {k}, A 0 (e + M) k g := A.measure_singleton_eq_zero (polynomial_size_bound_5.trans (Nat.le_add_left _ _))
  have h_loc_19870 : A 0 (e + M) 2 (exists_bounded_conjugate_cocharacter g M e) := A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.mul (Le.pow (Le.measure_singleton_eq_zero xM) (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero conditional_height_data)))
    (Le.pow (Le.add (Le.measure_singleton_eq_zero commute_ad) Le.exists_exponential_counting_parameters) (Le.add (Le.pow (Le.measure_singleton_eq_zero xM) (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero conditional_height_data))) Le.exists_exponential_counting_parameters)))
  generalize hμ : exists_bounded_conjugate_cocharacter g M e = μ at h_loc_19870
  obtain ⟨j, hj⟩ : ∃ j, j = μ + 4 * g ^ 2 + 1 := ⟨_, rfl⟩
  have xj : A 0 (e + M) 4 j := hj ▸ A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.add (Le.measure_singleton_eq_zero h_loc_19870) (Le.mul Le.exists_exponential_counting_parameters (Le.pow (Le.measure_singleton_eq_zero conditional_height_data) Le.exists_exponential_counting_parameters))) Le.exists_exponential_counting_parameters)
  have h_loc_23127 : A 0 (e + M) 6 (j * g) := A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.mul (Le.measure_singleton_eq_zero xj) (Le.measure_singleton_eq_zero conditional_height_data))
  have x1 : A 0 (e + M) 9 (ack 5 (j * g + 99)) := (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero h_loc_23127) Le.exists_exponential_counting_parameters)).le_succ_of_le_ack
  have h_le_6819 : A 0 (e + M) 11 (M * norm_kronecker_eq_mul (j * g)) := A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.mul (Le.measure_singleton_eq_zero xM) (Le.norm_group_error_le (Le.measure_singleton_eq_zero x1)))
  have hN : 0 < M * norm_kronecker_eq_mul (j * g) := Nat.mul_pos hM (Nat.factorial_pos _)
  have d1 : M ∣ M * norm_kronecker_eq_mul (j * g) := dvd_mul_right _ _
  have d2 : norm_kronecker_eq_mul (j * g) ∣ M * norm_kronecker_eq_mul (j * g) := dvd_mul_left _ _
  generalize M * norm_kronecker_eq_mul (j * g) = N at h_le_6819 hN d1 d2
  have deformed_anticommutator : A 0 (e + M) 13 (N ^ (2 * g)) := A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.pow (Le.measure_singleton_eq_zero h_le_6819) (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero conditional_height_data)))
  have cubic_parameter_bound : A 0 (e + M) 13 (N ^ (2 * (j * g))) := A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.pow (Le.measure_singleton_eq_zero h_le_6819) (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero h_loc_23127.mono)))
  have analytic_at_of_local_condition := (polynomial_estimate_of_height_data.1 g M 0 hM hd).1
  have l1 := (polynomial_estimate_of_height_data.1 g N 0 hN (hd.trans d1)).1
  obtain ⟨V', s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := lv g M N V analytic_at_of_local_condition l1 d1 hV
  obtain ⟨exists_square_decomposition_of_quartic, -, integral_coordinate_specialization⟩ := polynomial_estimate_of_height_data.1 (j * g) N (E 1 (ack (0 + 6) (e + M + 13))) hN d2
  have p := par g j M N e _ V V' analytic_at_of_local_condition l1 exists_square_decomposition_of_quartic d1 (A.exi_138 uniform_arithmetic_bounds) (xj.mono (k' := 13)) h_le_6819.mono deformed_anticommutator (hμ ▸ h_loc_19870.mono) hV s1 s2 he
  have h_loc_15550 : A 0 (e + M) 15 (E 1 (ack (0 + 6) (e + M + 13))) := A.map_bilinear_expression uniform_arithmetic_bounds le_rfl
  generalize E 1 (ack (0 + 6) (e + M + 13)) = δ at integral_coordinate_specialization p h_loc_15550
  have h_loc_16343 : A 0 (e + M) 14 (exists_integral_lift_of_integer N) := (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero h_le_6819) Le.exists_exponential_counting_parameters)).le_succ_of_le_ack
  have h_loc_15954 : A 0 (e + M) 19 (characteristic_locus (j * g) N δ 1) :=
    A.exists_ring_maps_with_nilpotent_images uniform_arithmetic_bounds (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.mul Le.exists_exponential_counting_parameters (Le.pow (Le.measure_singleton_eq_zero h_loc_23127.mono) Le.exists_exponential_counting_parameters)) Le.exists_exponential_counting_parameters))
      (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.add (Le.measure_singleton_eq_zero h_loc_15550) Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero h_loc_16343.mono)))
  rw [hμ, ← mul_vec_eq_zero_of_det_ne_zero] at p
  have k := key g j N μ δ _ _ V' l1 exists_square_decomposition_of_quartic (A.exi_138 uniform_arithmetic_bounds) (cubic_parameter_bound.mono (k' := 19)) h_loc_15954 (by omega) s1 integral_coordinate_specialization p
  have exp_ad_of_small_fixed_vector : A 0 (e + M) 23 (E 2 (ack (0 + 6) (e + M + 19))) := by
    rw [← exp_iterate_add 1 1]; exact A.decode_assignment uniform_arithmetic_bounds (A.map_bilinear_expression uniform_arithmetic_bounds le_rfl)
  exact (down g M N e _ V V' analytic_at_of_local_condition l1 d1 (A.exi_138 uniform_arithmetic_bounds) (h_le_6819.mono (k' := 23)) deformed_anticommutator.mono commute_ad hV s1 s2 determinant_product_equations_of_pos he (k.mono exp_ad_of_small_fixed_vector)).mono
    (A.map_bilinear_expression uniform_arithmetic_bounds le_rfl).mono

theorem top : polynomial_filtration_condition_2 := by
  intro key lv par down trace_sum_mul_of_commute polynomial_estimate_of_height_data g M hM hd
  obtain ⟨bM, polynomial_size_bound_5⟩ := contains_special_linear_of_level_dvd hM hd
  obtain ⟨analytic_at_of_local_condition, eq, -⟩ := polynomial_estimate_of_height_data.1 g M 0 hM hd
  have evr_100 : E 1 M ≤ exists_integral_lift_of_integer M := (error_le_of_box_approximation 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := trace_sum_mul_of_commute g M _ (fun e => ack 6 (e + M + 40)) analytic_at_of_local_condition eq ((bM.E 1).mono evr_100)
    ((valuation_comparison_of_relations bM (Le.pow (Le.measure_singleton_eq_zero le_rfl) (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero polynomial_size_bound_5)))).trans evr_100)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (separating_levels_of_arithmetic_bounds key lv par down polynomial_estimate_of_height_data hM hd)
  intro Γ hΓ V hV δ hc
  obtain ⟨a, b, c⟩ := polynomial_estimate_of_height_data.2 g M _ analytic_at_of_local_condition t Γ hΓ V hV δ hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[exists_integral_lift_of_integer M + 2] (δ + exists_integral_lift_of_integer M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ exists_integral_lift_of_integer M := (le_expansion 1 M).trans evr_100
    have it : ∀ y, ContainsSpecialLinear_1 y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y h_loc_18709 my n => by
      induction n with
      | zero => exact A.measure_singleton_eq_zero le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.decode_assignment h_loc_18709 (A.bounded_aeval_of_common_denominator h_loc_18709 (Le.add (Le.add (Le.measure_singleton_eq_zero ih) (Le.measure_singleton_eq_zero (A.measure_singleton_eq_zero my))) Le.exists_exponential_counting_parameters)).le_succ_of_le_ack
    have my : M ≤ δ + exists_integral_lift_of_integer M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.bounded_aeval_of_common_denominator (bM.mono my) (Le.pow (Le.measure_singleton_eq_zero (it _ (bM.mono my) my (exists_integral_lift_of_integer M + 2))) (Le.exists_exponential_counting_parameters (a := 2)))
    refine h1.trans ?_
    have uniform_arithmetic_bounds : ContainsSpecialLinear_1 (δ + M) := bM.mono (Nat.le_add_left _ _)
    have h_loc_16343 : A 0 (δ + M) 3 (exists_integral_lift_of_integer M) := (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero (A.measure_singleton_eq_zero (Nat.le_add_left M δ))) Le.exists_exponential_counting_parameters)).le_succ_of_le_ack
    have h2 : A 0 (δ + M) 5 (δ + exists_integral_lift_of_integer M + 1 + (5 * (exists_integral_lift_of_integer M + 2) + 2)) :=
      A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.add (Le.add (Le.measure_singleton_eq_zero (A.measure_singleton_eq_zero (Nat.le_add_right δ M))) (Le.measure_singleton_eq_zero h_loc_16343)) Le.exists_exponential_counting_parameters)
        (Le.add (Le.mul Le.exists_exponential_counting_parameters (Le.add (Le.measure_singleton_eq_zero h_loc_16343) Le.exists_exponential_counting_parameters)) Le.exists_exponential_counting_parameters))
    generalize δ + exists_integral_lift_of_integer M + 1 + (5 * (exists_integral_lift_of_integer M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := uniform_arithmetic_bounds; omega⟩
    rw [hw] at h2 ⊢
    refine ackermann_step_le 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ackermann_step_le 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  refine ⟨a, b.trans n, fun W hW x => ?_⟩
  obtain ⟨e', P, p1, p2⟩ := c W hW x
  exact ⟨e', P, p1.trans (Nat.cast_le.2 n), p2⟩

end PolynomialMatrix_4.U
