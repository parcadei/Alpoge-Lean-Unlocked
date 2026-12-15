import P.IterateGrowthBounds_M33989
import P.ExistsGeneratorsAndDerivations_M03905
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntermediateFieldMatrix.W
open IntermediateField GT ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Set Module UniformBounds_1 UniformBounds_1.DifferentialFieldExtensions
open UniformPoints_1.ArithmeticFunctionFamilies (exists_orthogonal_decomposition_with_bounds exists_aut_filtered_model_lift exists_generators_and_derivations low exi_138)
open Fintype (card)
open DynamicalSetting_1 (base_field)
theorem prod_pow_le_of_coordinate_bounds {j x c n : ℕ} (hc : UniformPoints_1.W.has_normalized_inverse_data 7 j x c) (hn : n ≤ x) : UniformPoints_1.W.has_normalized_inverse_data 7 (j + 8) x ((n + 1) * (2 * (c + 1) * (n + 3) * (n + 1)) ^ n + 2 * (c + 1) * (n + 3) + n) := by
  have t : UniformPoints_1.W.has_normalized_inverse_data 7 (j + 1 + 1 + 1) x (2 * (c + 1) * (n + 3)) := .mul (.mul .exists_exponential_counting_parameters (.resolution_step_of_smooth hc)) (.resolution_step_of_smooth (.measure_singleton_eq_zero hn))
  exact UniformPoints_1.W.has_normalized_inverse_data.add (.add (.mul (.resolution_step_of_smooth (.measure_singleton_eq_zero hn)) (.pow (.mul t (.resolution_step_of_smooth (.measure_singleton_eq_zero hn))) (.measure_singleton_eq_zero hn))) (t.mono (by omega))) (.measure_singleton_eq_zero hn)
theorem exists_uniform_degree_bound_1 {C : ℕ → ℕ → ℕ} (tot_100 : ∀ n m, C n m ≤ UniformPoints_1.W.E 100 (n + m)) {B : ℕ → ℕ} (coordinate_transform : ∀ s, B s ≤ UniformPoints_1.W.E (100 ^ 7) s) : ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ UniformPoints_1.W.E (100 ^ 8) (n + m)) ∧
    ∀ n m, 0 < f n m ∧ ∃ s, n ≤ s ∧ 2 * (C n m + 1) * (n + 3) ≤ s ∧ (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n ≤ s ∧ ∀ l > 0, l ≤ 2 * C n m ∨ l ≤ B s → l ∣ f n m := by
  refine ⟨fun n m => (C n m + C n m + B ((n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n)).factorial, fun n m => UniformPoints_1.W.has_normalized_inverse_data.mono (UniformPoints_1.W.has_normalized_inverse_data.factorial_mem_prime_of_log_norm_bound (UniformPoints_1.W.has_normalized_inverse_data.add ((UniformPoints_1.W.has_normalized_inverse_data.add (tot_100 n m) (tot_100 n m)).mono (by norm_num))
    (UniformPoints_1.W.has_normalized_inverse_data.cont_diff_at_complex_linear_apply (coordinate_transform _) (prod_pow_le_of_coordinate_bounds (tot_100 n m) (Nat.le_add_right n m))))) (by norm_num), fun n m => ⟨Nat.factorial_pos _, (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n, Nat.le_add_left _ _, (Nat.le_add_left _ _).trans (Nat.le_add_right _ _),
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), fun l analytic_at_of_local_condition h => Nat.dvd_factorial analytic_at_of_local_condition (h.elim (fun a => (a.trans_eq (two_mul _)).trans (Nat.le_add_right _ _)) fun a => a.trans (Nat.le_add_left _ _))⟩⟩
theorem specializes_of_normalized_monomials (submodule_bound_of_orbit_estimates : UniformPoints_1.W.residue_valuation_condition) (valuation_bound_of_torsion_orbit : UniformPoints_1.W.local_valuation_bound_1) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (homogeneous_descent_of_ratio_generation : UniformBounds_1.ratio_multiplier_intermediate_valuation_condition) : UniformPoints_1.W.com_125 := by
  obtain ⟨C, tot_100, hC⟩ := submodule_bound_of_orbit_estimates
  obtain ⟨B, coordinate_transform, hB⟩ := valuation_bound_of_torsion_orbit
  obtain ⟨F, cF, hF⟩ := exists_uniform_degree_bound_1 tot_100 coordinate_transform
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, exists_bezout_on_zero_locus, residue_approximation_of_discrete_norm, derivative_transformed_section, exists_monic_division_degree_bound⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ Ari_100 k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (uniform_algebra_bounds_of_dehomogenization k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (uniform_algebra_bounds_of_dehomogenization k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨analytic_at_of_local_condition, lv⟩, exi_136⟩ : ∃ l, (0 < l ∧ Ari_100 k K l) ∧ ∀ l', 0 < l' ∧ Ari_100 k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := exists_orthogonal_decomposition_with_bounds lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : eval_complexity_bound D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine arithmetic_family_of_dvd_1 uniform_algebra_bounds_of_dehomogenization lv (exists_monic_division_degree_bound l analytic_at_of_local_condition ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := exists_generators_and_derivations homogeneous_descent_of_ratio_generation q analytic_at_of_local_condition lv e
  obtain ⟨μ, mu_ne_zero, m1, dot_product_singleton_words⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at residue_approximation_of_discrete_norm derivative_transformed_section m1 t0
  by_cases v : ∀ b > 0, finrank k (ThetaAdditionLaw D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n exists_bezout_on_zero_locus x D L c n0 f top ?_ ⟨analytic_at_of_local_condition.trans_le lL, c0, exists_aut_filtered_model_lift hc hx, fun b exi_122 => ?_⟩ False.elim))
    · rcases lie_102 x _ _ (uniform_algebra_bounds_of_dehomogenization k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (theta_addition_pow_le _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (exi_138 t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans derivative_transformed_section, p⟩
    · rw [Fintype.card_fin]
      exact (v b exi_122).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b residue_approximation_of_discrete_norm) n)
  · push Not at v
    obtain ⟨b, exi_122, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ mu_ne_zero _ _ (Nat.mul_pos t0 exi_122) (m1 b) v
    exact .inl (dot_product_singleton_words ((exi_136 l' ⟨p0, p2⟩).trans p1))
end UniformPoints_1.IntermediateFieldMatrix.W
