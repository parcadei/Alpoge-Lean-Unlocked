import P.AnalyticAtMatrixOf_M58825

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4
open SiegelGeometry MvPolynomial
variable {g M : ℕ}

theorem arithmetic_analytic_bound.mono {b b' : ℕ} (h : arithmetic_analytic_bound g M b) (hb : b ≤ b') : arithmetic_analytic_bound g M b' := fun τ k 𝔫 X h1 h2 h3 h4 h5 =>
  let ⟨τ₁, k₁, a, b, c, d⟩ := h τ k 𝔫 X h1 h2 h3 h4 h5
  ⟨τ₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)), c, fun N₁ e =>
    let ⟨N, shifted_commutator_sandwich_eq_zero, mul_106⟩ := d N₁ e; ⟨N, shifted_commutator_sandwich_eq_zero, mul_106.trans (Nat.pow_le_pow_right (by omega) hb)⟩⟩
theorem matrix_transform_bounds.mono {c C C' : ℝ} (h : matrix_transform_bounds g c C) (hC : C ≤ C') : matrix_transform_bounds g c C' := fun 𝔩 τ N h1 h2 h3 =>
  let ⟨v, shifted_commutator_sandwich_eq_zero, mul_106⟩ := h 𝔩 τ N h1 h2 h3; ⟨v, fun a b => (shifted_commutator_sandwich_eq_zero a b).trans (by gcongr), mul_106⟩

theorem derivation_scalar_integrality.mono {C C' : ℕ → ℕ → ℕ} {κ κ' : ℕ} (h : derivation_scalar_integrality g M C κ) (hC : ∀ δ e, C δ e ≤ C' δ e) (h1 : ∀ δ, 1 ≤ C' δ 1)
    (hκ : κ ≤ κ') : derivation_scalar_integrality g M C' κ' := fun Γ hΓ V hV => ⟨(h Γ hΓ V hV).1, fun δ D e K he hK hc => by
  obtain ⟨a, b, c⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, _, k, -⟩ := hK
    exact le_trans Module.finrank_pos k
  have shifted_commutator_sandwich_eq_zero : (C δ e : ℝ) * (D : ℝ) ^ (1 / (e : ℝ)) ≤ C' δ e * (D : ℝ) ^ (1 / (e : ℝ)) := by gcongr; exact hC δ e
  have mul_106 : ((C δ 1 * D : ℝ)) ^ κ ≤ (C' δ 1 * D : ℝ) ^ κ' :=
    (by gcongr; exact hC δ 1 : _ ≤ (C' δ 1 * D : ℝ) ^ κ).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (h1 δ) hD) hκ)
  refine ⟨a, b.trans shifted_commutator_sandwich_eq_zero, fun W hW => ?_⟩
  obtain ⟨d, S, s1, γ, 𝔥, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := c W hW
  refine ⟨fun x => ?_, S, s1, γ, 𝔥, s2, fun A hA => Submodule.span_mono ?_ (mul_vec_eq_zero_of_det_ne_zero A hA)⟩
  · obtain ⟨e', P, p1, p2⟩ := d x
    exact ⟨e', P, p1.trans shifted_commutator_sandwich_eq_zero, p2⟩
  · rintro B ⟨evr_100, Z, blm_100, def_100⟩
    exact ⟨evr_100, Z, blm_100, fun i j => (def_100 i j).trans mul_106⟩⟩

theorem refinement_le_ack (k x : ℕ) : exists_ring_maps_with_nilpotent_images k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, refinement_succ_eq_mul, pow_add]
    have h1 : 2 ^ exists_ring_maps_with_nilpotent_images k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ exists_ring_maps_with_nilpotent_images k x = z at h1 ⊢
    omega
theorem iterate_le_ackermann_2 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, growth_succ_1]
    refine (refinement_le_ack _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem valuation_bound_of_four_term_relation (n : ℕ) {x b₁ b₂ δ e : ℕ} (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) (x1 : b₁ ≤ x) (deformed_anticommutator : b₂ ≤ x) (cubic_parameter_bound : δ ≤ x) (delta_le_initial_mul_pow_two : e ≤ x) :
    (exists_ring_maps_with_nilpotent_images 3 b₁ * (exists_ring_maps_with_nilpotent_images (n + 27) (δ + 1 + 16 * b₁ * e + b₂) + 1)) ^ 8 ≤ exists_ring_maps_with_nilpotent_images (n + 40) x := by
  have mixed_anticommutator_eq_scaled_delta : exists_ring_maps_with_nilpotent_images 3 b₁ ≤ exists_ring_maps_with_nilpotent_images (n + 31) x := (matrix_diff_mono 3 x1).trans (refinement_mono_left (by omega) x)
  have y2 : exists_ring_maps_with_nilpotent_images (n + 27) (δ + 1 + 16 * b₁ * e + b₂) ≤ exists_ring_maps_with_nilpotent_images (n + 31) x := by
    have : Le 4 x (δ + 1 + 16 * b₁ * e + b₂) :=
      Le.add (Le.add (Le.add (Le.measure_singleton_eq_zero cubic_parameter_bound) Le.exists_exponential_counting_parameters) (Le.mul (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero x1)) (Le.measure_singleton_eq_zero delta_le_initial_mul_pow_two))) (Le.measure_singleton_eq_zero deformed_anticommutator)
    rw [show n + 31 = n + 27 + 4 from rfl, ← map_polynomial_map (n + 27) 4]
    exact matrix_diff_mono _ (this uniform_arithmetic_bounds)
  have h_loc_18709 := uniform_arithmetic_bounds.exists_ring_maps_with_nilpotent_images (n + 31)
  rw [show n + 40 = 9 + (n + 31) by ring, ← map_polynomial_map 9]
  generalize exists_ring_maps_with_nilpotent_images (n + 31) x = y at *
  generalize exists_ring_maps_with_nilpotent_images 3 b₁ = z at *
  generalize exists_ring_maps_with_nilpotent_images (n + 27) _ = w at *
  have : Le 9 y ((z * (w + 1)) ^ 8) := Le.pow (Le.mul (Le.measure_singleton_eq_zero mixed_anticommutator_eq_scaled_delta) (Le.add (Le.measure_singleton_eq_zero y2) Le.exists_exponential_counting_parameters)) Le.exists_exponential_counting_parameters
  exact this h_loc_18709

theorem top (hq : ∀ g M, 0 < M → ∀ T, T ∈ relation_witness_subsets g M ↔ weighted_degree_sequence_condition.finite_witness_condition T) : polynomial_filtration_condition_2 := by
  intro good frame exists_quadratic_lattice_bound arithmetic_analytic_property scaled_matrix_product_expansion lie_102 pairing_bound_of_geometric_decay eqn ht complex_of_rooted_direction_system g M hM hd
  have g_of_lefschetz_and_symmetric_operators := good g M hM hd
  generalize hb : E 20 M = b at g_of_lefschetz_and_symmetric_operators
  have definable_vector_combination := g_of_lefschetz_and_symmetric_operators.exi_138
  obtain ⟨e1, e2⟩ := pairing_bound_of_geometric_decay g M b g_of_lefschetz_and_symmetric_operators
  have lv : weighted_degree_sequence_condition.Ari_100 g M := ⟨dvd_trans ⟨4, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd, ⟨_, g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion, hq g M hM⟩, g_of_lefschetz_and_symmetric_operators.exists_independent_descent, _, e1⟩
  have h := ht g M _ lv ⟨g_of_lefschetz_and_symmetric_operators.mono (le_expansion 30 b), e1, (eqn g M b g_of_lefschetz_and_symmetric_operators lv).mono (up le_rfl)⟩
  rw [exp_iterate_add] at h
  have c := complex_of_rooted_direction_system g M _ (definable_vector_combination.E _) (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.standard_growth_le) hM (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [exp_iterate_add] at c
  have lo := g_of_lefschetz_and_symmetric_operators.low.trans g_of_lefschetz_and_symmetric_operators.le.1
  have t := scaled_matrix_product_expansion g M _ (exists_alg_hom_of_relations _ lo) (arithmetic_analytic_property g M b g_of_lefschetz_and_symmetric_operators)
  rw [exp_iterate_add] at t
  have exists_finite_level_representatives : (0 : ℝ) < N.dist_le_of_rare_residue_error g := by exact_mod_cast N.residue_error_bound_pos g
  have f := frame g M _ N.admissible_witt_coordinate _ _ _ g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion g_of_lefschetz_and_symmetric_operators.exists_independent_descent g_of_lefschetz_and_symmetric_operators.as (le_trans (by norm_num) (definable_vector_combination.E _)) (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.le.1) (exists_alg_hom_of_relations _ g_of_lefschetz_and_symmetric_operators.le.2)
    (one_div_pos.2 exists_finite_level_representatives) g_of_lefschetz_and_symmetric_operators.red.1 g_of_lefschetz_and_symmetric_operators.red.2.1 ((exists_quadratic_lattice_bound g _ b definable_vector_combination g_of_lefschetz_and_symmetric_operators.standard_growth_le (one_div_pos.2 exists_finite_level_representatives)
      (by rw [one_div, inv_inv]; exact_mod_cast g_of_lefschetz_and_symmetric_operators.red.2.2)).mono (le_exp_bound_of_le le_rfl)) c (lie_102 g M _ hM (exists_alg_hom_of_relations _ lo) t)
  have k : E 74 b ≤ exists_integral_lift_of_integer M := by
    rw [← hb, exp_iterate_add]
    exact (iterate_le_ackermann_2 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine f.mono (fun δ e => ?_) (fun δ => Nat.two_pow_pos _)
    (le_trans (con_101 definable_vector_combination (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl))) k)
  unfold characteristic_locus
  generalize exists_integral_lift_of_integer M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + e + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have deformed_anticommutator : E (1 + 2) b ≤ δ + e + κ := (up le_rfl).trans x1
  have cubic_parameter_bound : δ ≤ δ + e + κ := by omega
  have delta_le_initial_mul_pow_two : e ≤ δ + e + κ := by omega
  have uniform_arithmetic_bounds : ContainsSpecialLinear_1 (δ + e + κ) := (definable_vector_combination.E _).mono x1
  exact valuation_bound_of_four_term_relation _ uniform_arithmetic_bounds x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two

end PolynomialMatrix_4
